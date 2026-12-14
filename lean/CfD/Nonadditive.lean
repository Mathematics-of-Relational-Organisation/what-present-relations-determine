module

public import CfD.Exchange
public import CfD.Leaf

/-! A reversible, nonadditive delivery can support reliable comparison
without exchanging the two exterior forms (§6). -/

@[expose] public section

namespace CfD.Nonadditive
open CfD.History
open CfD.Leaf CfD.Exchange
abbrev Z := K × K
abbrev Space := K × Z
def v (z : Z) := z.1
def w (z : Z) := z.2
def r (_ : Unit) (z : Z) : K := if z.1 = 0 then 1 - z.2 else z.2
def s (_ : Unit) := v
def t (x : Space) : Space := (hit (r () x.2) x.1, x.1, v x.2)
def invT (y : Space) : Space :=
  let delivered := hit y.1 y.2.1
  (y.2.1, y.2.2, if y.2.2 = 0 then 1 - delivered else delivered)
def f (_ : Unit) : Equiv.Perm Space :=
  ⟨t, invT, by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩

def d (x : Space) : K :=
  let (u, a, b) := x
  if a ≠ b then a-b else if u ≠ a then u-a else if u = 0 then 2 else 0

theorem law : Law f v w r s := fun _ _ => ⟨rfl,rfl,rfl⟩

theorem cert : Consistent (previous f) (delta v) d := by
  intro i
  cases i
  decide

theorem reliable : Reliable f v w := by
  have test : ∀ x : Space, delta v x ≠ 0 → (x.1 = w x.2 ↔ d x + delta v x = 0) := by decide
  intro x p hx hp
  rw [← certified cert hp]
  exact test x hx

/-- All structural hypotheses of 6.1 except additivity of the delivered row.
Reliability is stated on actual held-form histories. -/
theorem counterexample :
    Law f v w r s ∧ AdditiveForm v ∧ AdditiveForm w ∧ (∃ z, v z ≠ w z) ∧
    ¬ AdditiveForm (r ()) ∧
    ReadsForms (previous f) Prod.fst () (fun x => x.1 = w x.2) ∧ ¬ Swaps v w r s := by
  refine ⟨law, fun _ _ => rfl, fun _ _ => rfl, ⟨(0,1), by decide⟩, ?_, ?_, ?_⟩
  · exact fun h => (by decide : r () (0 + 0) ≠ r () 0 + r () 0) (h 0 0)
  · exact (reads_forms_iff () (e := Prod.fst) (calibrated law) _).mpr reliable
  · exact fun h => (by decide : r () 0 ≠ w 0) (h () 0).1

end CfD.Nonadditive
