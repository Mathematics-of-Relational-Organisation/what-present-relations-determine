module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Logic.Function.Iterate

/-! Future identity recovers the past of the same observations for a closed
permutation, or with a common specified sequence of reversible actions. -/
@[expose] public section

namespace CfD.Continuing

variable {X Y A : Type*}

def Same (f : X → X) (obs : X → Y) (x y : X) :=
  ∀ n : ℕ, obs (f^[n] x) = obs (f^[n] y)

theorem now {f : X → X} {obs : X → Y} {x y : X} (h : Same f obs x y) :
    obs x = obs y := h 0

theorem stable {f : X → X} {obs : X → Y} {x y : X} (h : Same f obs x y) :
    Same f obs (f x) (f y) := by
  intro n
  simpa only [Function.iterate_succ_apply] using h (n+1)

/-- A simultaneous return for two points follows by a collision of pairs. -/
theorem period [Finite X] (f : X ≃ X) (x y : X) :
    ∃ n : ℕ, f^[n+1] x=x ∧ f^[n+1] y=y := by
  let q : ℕ → X × X := fun n => (f^[n] x, f^[n] y)
  have collision : ∃ i j, i < j ∧ q i=q j := by
    obtain ⟨a,b,d,h⟩ := Finite.exists_ne_map_eq_of_infinite q
    rcases lt_or_gt_of_ne d with lt|gt
    · exact ⟨a,b,lt,h⟩
    · exact ⟨b,a,gt,h.symm⟩
  obtain ⟨i,j,lt,e⟩ := collision
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt lt
  have h := congrArg Prod.fst e
  have g := congrArg Prod.snd e
  change f^[i] x = f^[i+n+1] x at h
  change f^[i] y = f^[i+n+1] y at g
  rw [Nat.add_assoc,Function.iterate_add_apply] at h g
  exact ⟨n,(f.injective.iterate i) h.symm,(f.injective.iterate i) g.symm⟩

theorem past [Finite X] (f : X ≃ X) {obs : X → Y} {x y : X}
    (h : Same f obs x y) : Same f obs (f.symm x) (f.symm y) := by
  obtain ⟨n,hx,hy⟩ := period f x y
  rw [Function.iterate_succ_apply'] at hx hy
  rw [← f.eq_symm_apply.mpr hx,← f.eq_symm_apply.mpr hy]
  intro k
  simpa only [Function.iterate_add_apply] using h (k+n)

theorem past_three [Finite X] (f : X ≃ X) {obs : X → Y} {x y : X}
    (h : Same f obs x y) :
    obs x=obs y ∧ obs (f.symm x)=obs (f.symm y) ∧
    obs (f.symm (f.symm x))=obs (f.symm (f.symm y)) :=
  ⟨now h,now (past f h),now (past f (past f h))⟩

theorem return_value [Finite X] (f : X ≃ X) {obs : X → Y} {x y : X}
    (h : Same f obs x y) :
    (obs x=obs (f.symm (f.symm x))) ↔ (obs y=obs (f.symm (f.symm y))) := by
  obtain ⟨a,_,c⟩ := past_three f h
  rw [a,c]

/-- Any equivalence stable under a permutation is also stable backwards
on a finite space. This can be applied to each common label. -/
theorem inverse_closed [Finite X] (f : X ≃ X) (R : X → X → Prop)
    (forward : ∀ x y, R x y → R (f x) (f y)) (x y : X) (h : R x y) :
    R (f.symm x) (f.symm y) := by
  obtain ⟨n,hx,hy⟩ := period f x y
  rw [Function.iterate_succ_apply'] at hx hy
  rw [← f.eq_symm_apply.mpr hx,← f.eq_symm_apply.mpr hy]
  have all (i : ℕ) : R (f^[i] x) (f^[i] y) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact forward _ _ ih
  exact all n

/-- When the last label is unavailable, the predecessor class is
unique exactly when all induced forward actions agree. -/
theorem unreported [Finite X] (f : A → X ≃ X) (R : X → X → Prop)
    (forward : ∀ i x y, R x y → R (f i x) (f i y)) :
    (∀ i j x y, R x y → R ((f i).symm x) ((f j).symm y)) ↔
    (∀ i j x y, R x y → R (f i x) (f j y)) := by
  constructor
  · intro h i j x y r
    have t := h j i (f i x) (f i y) (forward i _ _ r)
    simpa using forward j _ _ t
  · intro h i j x y r
    have t := h j i ((f i).symm x) ((f i).symm y)
      (inverse_closed (f i) R (forward i) _ _ r)
    simpa using inverse_closed (f j) R (forward j) _ _ t

end CfD.Continuing
