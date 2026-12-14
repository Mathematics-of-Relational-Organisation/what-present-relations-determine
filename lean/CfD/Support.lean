module

public import CfD.Dimension

/-! A least group of roles for arbitrary families of finite linear records.
Each word has its own ordered list of future increment rows. -/

@[expose] public section

namespace CfD.Support
open CfD.History

variable {R I : Type*}
abbrev Row (R : Type*) := (R → K) →ₗ[K] K

def emit (a : K) (l : List K) := if a = 0 then l else a :: l

def record (l : List (Row R)) (x : R → K) :=
  l.foldr (fun f tail => emit (f x) tail) []

theorem cancel (a : K) (l k : List K) (h : emit a l = emit a k) : l = k := by
  unfold emit at h
  split at h
  · exact h
  · exact (List.cons.inj h).2

theorem choices : ∀ a b : K, b ≠ 0 → ∃ s t : K, a+s*b=1 ∧ a+t*b= -1 := by decide

/-- On an affine line a nonconstant first row can emit both signs.
The rest of the word cannot change that first emitted sign. -/
theorem hidden (x z : R → K) (l : List (Row R))
    (h : ∀ s t : K, record l (x + s • z) = record l (x + t • z)) :
    ∀ f ∈ l, f z = 0 := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have first (s t : K) :
        emit (f x+s*f z) (record l (x+s • z)) =
        emit (f x+t*f z) (record l (x+t • z)) := by
      simpa only [record, List.foldr_cons, map_add, map_smul, smul_eq_mul] using h s t
    have eq : f z = 0 := by
      by_contra ne
      obtain ⟨s,t,p,q⟩ := choices (f x) (f z) ne
      have a := first s t
      rw [p,q] at a
      simp only [emit, ite_eq_right one_ne_zero, ite_eq_right (neg_ne_zero.mpr one_ne_zero),
        List.cons.injEq] at a
      exact (show (1 : K) ≠ -1 by decide) a.1
    have tail : ∀ s t : K, record l (x+s • z) = record l (x+t • z) := by
      intro s t
      have a := first s t
      simp only [eq, mul_zero, add_zero] at a
      exact cancel _ _ _ a
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hl
    · exact eq
    · exact ih tail _ hl

variable [DecidableEq R]

def coefficient (f : Row R) (i : R) := f (Pi.single i 1)

def uses (rows : I → List (Row R)) (i : R) :=
  ∃ w, ∃ f ∈ rows w, coefficient f i ≠ 0

def enough (rows : I → List (Row R)) (e a : R) (S : Set R) :=
  ∀ x y : R → K, x e ≠ x a → (∀ k ∈ S, x k = y k) →
    ∀ w, record (rows w) x = record (rows w) y

theorem expand [Fintype R] (f : Row R) (x : R → K) :
    f x = ∑ i, x i * coefficient f i := by
  have decomp : (∑ i : R, x i • Pi.single i (1 : K)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    f x = f (∑ i, x i • Pi.single i (1 : K)) := congrArg f decomp.symm
    _ = _ := by simp [map_sum, coefficient]

theorem of_support [Fintype R] (rows : I → List (Row R)) (S : Set R)
    (support : ∀ i, uses rows i → i ∈ S)
    (x y : R → K) (agree : ∀ j ∈ S, x j = y j) (w : I) (f : Row R) (hf : f ∈ rows w) :
    f x = f y := by
  rw [expand f x, expand f y]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : coefficient f i = 0
  · simp [h]
  · rw [agree i (support i ⟨w, f, hf, h⟩)]

theorem least [Fintype R] (rows : I → List (Row R)) {e a : R} (ne : e ≠ a)
    (S : Set R) (he : e ∈ S) (ha : a ∈ S) :
    enough rows e a S ↔ ∀ i, uses rows i → i ∈ S := by
  constructor
  · rintro ok i ⟨w,f,hf,d⟩
    by_contra outside
    let x : R → K := Pi.single a 1
    let z : R → K := Pi.single i 1
    have fixed (s : K) (j : R) (hj : j ∈ S) : (x + s • z) j = x j := by
      have ji : j ≠ i := fun h => outside (h ▸ hj)
      simp [z, ji]
    apply d
    apply hidden x z (rows w) _ f hf
    intro s t
    apply ok
    · rw [fixed s e he, fixed s a ha]
      simp [x, ne]
    · intro j hj
      rw [fixed s j hj, fixed t j hj]
  · intro support x y _ agree w
    have same := of_support rows S support x y agree w
    generalize rows w = l at *
    induction l with
    | nil => rfl
    | cons f l ih =>
      change emit (f x) (record l x) = emit (f y) (record l y)
      rw [same f List.mem_cons_self, ih (fun g h => same g (List.mem_cons_of_mem _ h))]

/-- Any erased-record reader on the whole live slice fixes the original
ordered increments, even at nonlive inputs. Full coordinate freedom and
linearity are essential to this implication. -/
theorem determined [Fintype R] (rows : I → List (Row R)) {e a : R} (ne : e ≠ a)
    (S : Set R) (he : e ∈ S) (ha : a ∈ S) (ok : enough rows e a S)
    (x y : R → K) (agree : ∀ j ∈ S, x j = y j) (w : I) (f : Row R) (hf : f ∈ rows w) :
    f x = f y := by
  have support := (least rows ne S he ha).mp ok
  exact of_support rows S support x y agree w f hf

theorem erasure [Fintype R] (rows : I → List (Row R)) {e a : R} (ne : e ≠ a)
    (S : Set R) (he : e ∈ S) (ha : a ∈ S) :
    enough rows e a S ↔ ∀ x y : R → K, x e ≠ x a → (∀ j ∈ S, x j = y j) →
      ∀ w, (rows w).map (fun f => f x) = (rows w).map (fun f => f y) := by
  constructor
  · intro ok x y _ eq w
    exact List.map_congr_left (determined rows ne S he ha ok x y eq w)
  · intro raw x y live eq w
    have h := raw x y live eq w
    have erase (l : List (Row R)) (z : R → K) :
        record l z = (l.map (fun f => f z)).foldr emit [] := by
      simp only [record, List.foldr_map]
    rw [erase, erase, h]

end CfD.Support
