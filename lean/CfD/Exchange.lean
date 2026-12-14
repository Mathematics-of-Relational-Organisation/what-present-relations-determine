module

public import CfD.History
public import CfD.Leaf

/-! The exterior is arbitrary except for its two reported outputs. The laws
below express one delivery, its reciprocal reply and isolation in between.
No information about past forms is assigned to the witness. -/

@[expose] public section

namespace CfD.Exchange
open CfD.History CfD.Leaf

variable {X I : Type*}
variable (step : I → Equiv.Perm (F × X)) (v w : X → F) (r s : I → X → F)

def previous (i : I) : F × X → F × X := (step i).symm
def delta (x : F × X) : F := x.1 - v x.2

def Law : Prop := ∀ i (x : F × X),
  (step i x).1 = hit (r i x.2) x.1 ∧
  v (step i x).2 = x.1 ∧ w (step i x).2 = s i x.2

def Reliable : Prop := ∀ (x : F × X) p, delta v x ≠ 0 →
  Prior (previous step) (delta v) x p →
  (x.1 = w x.2 ↔ p + delta v x = 0)

def Swaps : Prop := ∀ i z, r i z = w z ∧ s i z = v z

variable {step v w r s}

theorem back_roles (law : Law step v w r s) (i : I) (x : F × X) :
    let y := previous step i x
    x.1 = hit (r i y.2) y.1 ∧ v x.2 = y.1 ∧ w x.2 = s i y.2 := by
  simpa only [previous, Equiv.apply_symm_apply] using law i ((step i).symm x)

theorem calibrated (law : Law step v w r s) (i : I) (x : F × X) :
    delta v x = x.1 - (previous step i x).1 :=
  congrArg (fun t => x.1 - t) (back_roles law i x).2.1

theorem one_step (law : Law step v w r s) (ok : Reliable step v w)
    (i : I) (x : F × X) (live : x.1 ≠ r i x.2) {p : F}
    (past : Prior (previous step) (delta v) (step i x) p) :
    hit (r i x.2) x.1 = s i x.2 ↔ p + (hit (r i x.2) x.1 - x.1) = 0 := by
  obtain ⟨e, a, b⟩ := law i x
  have h : delta v (step i x) ≠ 0 := by
    rw [delta, e, a, sub_ne_zero]
    exact mt (next_silent _ _).mp live
  simpa only [delta, e, a, b] using ok _ _ h past

theorem regular (law : Law step v w r s) (ok : Reliable step v w)
    (i : I) (z : X) : twice (v z) (r i z) (s i z) := by
  intro u uv ur
  have t : Prior (previous step) (delta v) (step i (u, z)) (u - v z) := by
    have e : previous step i (step i (u, z)) = (u, z) := (step i).symm_apply_apply _
    have nz : delta v (previous step i (step i (u, z))) ≠ 0 := by
      rw [e]; exact sub_ne_zero.mpr uv
    simpa only [e, delta] using Prior.hit (back := previous step) (inc := delta v) i (step i (u, z)) nz
  exact (one_step law ok i (u, z) ur t).trans
    ((show ∀ a b c : F, a - b + (c - a) = 0 ↔ c = b by decide) u (v z) _)

theorem forced_exchange [Add X] (law : Law step v w r s) (ok : Reliable step v w)
    (hv : AdditiveForm v) (hw : AdditiveForm w) (hr : ∀ i, AdditiveForm (r i))
    (z₀ : X) (different : v z₀ ≠ w z₀) : Swaps v w r s := by
  have copy (i : I) (z : X) := copies _ _ _ (regular law ok i z)
  intro i
  let y := previous step i (v z₀, z₀)
  have out : r i y.2 ≠ s i y.2 := by
    obtain ⟨e, a, b⟩ := back_roles law i (v z₀, z₀)
    change v z₀ = hit (r i y.2) y.1 at e
    change v z₀ = y.1 at a
    change w z₀ = s i y.2 at b
    rw [← a] at e
    exact fun h => different (((next_silent _ _).mp e.symm).trans (h.trans b.symm))
  apply forced v w (r i) (s i) hv hw (hr i) z₀ y.2 different out (regular law ok i)
  intro z wv vr
  let x := (v z, z)
  have h : delta v (previous step i x) = v z - w z := by
    obtain ⟨_, a, b⟩ := back_roles law i x
    rw [copy] at b
    rw [delta, ← a, ← b]
  have t : Prior (previous step) (delta v) x (v z - w z) := by
    rw [← h]
    exact .hit i x (by rw [h]; exact sub_ne_zero.mpr wv.symm)
  have past : Prior (previous step) (delta v) (step i x) (v z - w z) := by
    have e : previous step i (step i x) = x := (step i).symm_apply_apply _
    exact .skip i _ (by rw [e]; exact sub_self _) (by rw [e]; exact t)
  exact (one_step law ok i x vr past).trans
    ((show ∀ a b c : F, a - b + (c - a) = 0 ↔ c = b by decide) (v z) (w z) _)

theorem exchange_suffices (law : Law step v w r s) (sw : Swaps v w r s) :
    Reliable step v w := by
  have edge (i : I) (x : F × X) :
      let y := previous step i x
      x.1 = hit (w y.2) y.1 ∧ v x.2 = y.1 ∧ w x.2 = v y.2 := by
    obtain ⟨e, a, b⟩ := back_roles law i x
    exact ⟨e.trans (congrArg (fun t => hit t _) (sw i _).1), a, b.trans (sw i _).2⟩
  intro x p live past
  cases past with
  | hit i x _ =>
    obtain ⟨_, a, b⟩ := edge i x
    rw [b, delta, delta, a]
    exact (show ∀ u v t : F, t = v ↔ u - v + (t - u) = 0 by decide) _ _ _
  | skip i x quiet earlier =>
    let y := previous step i x
    obtain ⟨e, a, b⟩ := edge i x
    have same : y.1 = v y.2 := sub_eq_zero.mp quiet
    have nonzero : y.1 ≠ w y.2 := by
      rw [delta, sub_ne_zero, a, e] at live
      exact fun h => live ((next_silent _ _).mpr h)
    cases earlier with
    | hit j _ _ =>
      obtain ⟨_, c, d⟩ := edge j y
      rw [b, delta, delta, a, e, ← c, ← d]
      exact (show ∀ u v w : F, u = v → u ≠ w →
        (hit w u = v ↔ v - w + (hit w u - u) = 0) by decide) _ _ _ same nonzero
    | skip j _ h _ =>
      obtain ⟨_, c, d⟩ := edge j y
      exact (nonzero (same.trans (c.trans ((sub_eq_zero.mp h).trans d.symm)))).elim

theorem reliability_iff [Add X] (law : Law step v w r s)
    (hv : AdditiveForm v) (hw : AdditiveForm w) (hr : ∀ i, AdditiveForm (r i))
    (z₀ : X) (different : v z₀ ≠ w z₀) :
    Reliable step v w ↔ Swaps v w r s :=
  ⟨fun h => forced_exchange law h hv hw hr z₀ different, exchange_suffices law⟩

/-- The same necessity and sufficiency against histories of actual held
forms. The success condition mentions no proposed past increment. -/
theorem historical_exchange [Add X] (base : I) (law : Law step v w r s)
    (hv : AdditiveForm v) (hw : AdditiveForm w) (hr : ∀ i, AdditiveForm (r i))
    (z₀ : X) (different : v z₀ ≠ w z₀) :
    ReadsForms (previous step) Prod.fst base (fun x => x.1 = w x.2) ↔ Swaps v w r s :=
  (reads_forms_iff base (e := Prod.fst) (calibrated law) _).trans
    (reliability_iff law hv hw hr z₀ different)

end CfD.Exchange
