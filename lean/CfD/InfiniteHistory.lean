module

public import CfD.History

/-! An infinite, calibrated family with a correct answer on every live input
and conflicting predecessors at one silent input (§4). -/

@[expose] public section

namespace CfD.InfiniteHistory
open CfD.History

abbrev X := ℤ × Bool

def sign (s : Bool) : K := if s then -1 else 1

def form (x : X) : K := if x.1 < 0 then ((x.1 : K) + 1) * sign x.2 else 0
def delta (x : X) : K := if x.1 < 0 then sign x.2 else 0

def back (i : Bool) (x : X) : X :=
  (x.1 - 1, if x.1 = 0 ∧ i = true then !x.2 else x.2)

def forward (i : Bool) (x : X) : X :=
  (x.1 + 1, if x.1 + 1 = 0 ∧ i = true then !x.2 else x.2)

theorem bijective (i : Bool) : Function.Bijective (back i) := by
  have l : Function.LeftInverse (forward i) (back i) := by
    rintro ⟨n,s⟩
    by_cases h : n = 0 ∧ i = true <;> simp [back, forward, h]
  have r : Function.RightInverse (forward i) (back i) := by
    rintro ⟨n,s⟩
    by_cases h : n + 1 = 0 ∧ i = true <;> simp [back, forward, h]
    omega
  exact ⟨l.injective,r.surjective⟩

theorem calibrated (i : Bool) (x : X) : delta x = form x - form (back i x) := by
  obtain ⟨n,s⟩ := x
  by_cases h : n < 0
  · have h' : n - 1 < 0 := by omega
    simp [back, delta, form, h, h', ne_of_lt h, add_mul]
  by_cases hz : n = 0
  · subst n
    simp [back, delta, form]
  have h' : ¬n - 1 < 0 := by omega
  simp [back, delta, form, h, h']

theorem earlier (x : X) (i : Bool) (hx : delta x ≠ 0) :
    delta (back i x) = delta x := by
  have hn : x.1 < 0 := by
    by_contra h
    simp [delta,h] at hx
  have h' : x.1 - 1 < 0 := by omega
  simp [back,delta,hn,h',ne_of_lt hn]

theorem no_return (x : X) (p : K) (hx : delta x ≠ 0) (hp : Prior back delta x p) :
    ¬ p + delta x = 0 := by
  cases hp with
  | hit i _ _ =>
    rw [earlier x i hx]
    exact (by decide : ∀ t : K, t ≠ 0 → t + t ≠ 0) _ hx
  | skip i _ quiet _ => exact (hx ((earlier x i hx).symm.trans quiet)).elim

theorem obstruction : Recovers back delta ∧ ¬ ∃ d, Consistent back delta d := by
  refine ⟨⟨fun _ => False, fun x p hx hp => iff_of_false id (no_return x p hx hp)⟩, ?_⟩
  rintro ⟨d, cert⟩
  have a : d (0,false) = 1 := by
    rw [cert false, ite_eq_right (by decide)]
    decide
  have b : d (0,false) = -1 := by
    rw [cert true, ite_eq_right (by decide)]
    decide
  exact (by decide : (1:K) ≠ -1) (a.symm.trans b)

end CfD.InfiniteHistory
