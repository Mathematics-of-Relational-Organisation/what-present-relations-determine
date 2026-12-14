module

public import CfD.Forms

/-! Necessary exchange for an isolated receiver with one reciprocal partner.
After the reply the receiver holds u, the partner v, and the witness w.
The copy constraint on w is derived when these intervals are linked. -/

@[expose] public section

namespace CfD.Leaf

abbrev F := ZMod 3
def hit (s x : F) := Forms.op s x

theorem undo : ∀ x s : F, hit (hit s x) s = x := by decide

/-- v -> u -> hit r u are two effective changes. The proposed retained
form s must give the right comparison for every possible u. -/
def twice (v r s : F) : Prop :=
  ∀ u : F, u ≠ v → u ≠ r → (hit r u = s ↔ hit r u = v)

theorem copies (v r s : F) (h : twice v r s) : s = v := by
  have key : ∀ a b c : F, (∀ u : F, u ≠ a → u ≠ b → (hit b u = c ↔ hit b u = a)) → c = a := by
    decide
  exact key v r s h

/-- If u=v the previous delivery was silent. When w≠v the last actual
change was w -> v. -/
theorem skips : ∀ v w r : F,
    (w ≠ v → v ≠ r → (hit r v = v ↔ hit r v = w)) → v = w ∨ r = v ∨ r = w := by decide

set_option synthInstance.maxSize 2000 in
theorem pencil : ∀ a b c d : F, a ≠ 0 → b ≠ 0 →
    (c ≠ 0 ∧ d ≠ 0) ∨ (c + a ≠ 0 ∧ d + b ≠ 0) ∨
    (c + a + a ≠ 0 ∧ d + b + b ≠ 0) := by decide

variable {X : Type*} [Add X]
def AdditiveForm (f : X → F) := ∀ x y, f (x + y) = f x + f y

theorem avoid_two (f g : X → F) (hf : AdditiveForm f) (hg : AdditiveForm g)
    (a b : X) (fa : f a ≠ 0) (gb : g b ≠ 0) :
    ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
  by_cases ga : g a = 0
  · by_cases fb : f b = 0
    · exact ⟨a + b, by rw [hf, fb, add_zero]; exact fa, by rw [hg, ga, zero_add]; exact gb⟩
    · exact ⟨b, fb, gb⟩
  · exact ⟨a, fa, ga⟩

/-- Three proper additive kernels cannot cover a space over the three forms. -/
theorem cover (f g h : X → F) (hf : AdditiveForm f) (hg : AdditiveForm g)
    (hh : AdditiveForm h) (a b : X) (fa : f a ≠ 0) (gb : g b ≠ 0)
    (covered : ∀ x, f x = 0 ∨ g x = 0 ∨ h x = 0) : ∀ x, h x = 0 := by
  obtain ⟨z, fz, gz⟩ := avoid_two f g hf hg a b fa gb
  have hz : h z = 0 := ((covered z).resolve_left fz).resolve_left gz
  intro x
  rcases pencil (f z) (g z) (f x) (g x) fz gz with ok | ok | ok
  · exact ((covered x).resolve_left ok.1).resolve_left ok.2
  · have k := covered (x + z)
    rw [hf, hg, hh, hz, add_zero] at k
    exact (k.resolve_left ok.1).resolve_left ok.2
  · have k := covered (x + z + z)
    rw [hf, hg, hh, hf x z, hg x z, hh x z, hz, add_zero, add_zero] at k
    exact (k.resolve_left ok.1).resolve_left ok.2

theorem difference {f g : X → F} (hf : AdditiveForm f) (hg : AdditiveForm g) :
    AdditiveForm (fun x => f x - g x) := by
  intro x y
  simp only [hf x y, hg x y, add_sub_add_comm]

/-- v,w are the input rows of the partner and witness. r,s are the two
outputs of the exterior. The second premise uses the previous copy. -/
theorem forced (v w r s : X → F)
    (hv : AdditiveForm v) (hw : AdditiveForm w) (hr : AdditiveForm r)
    (x y : X) (input : v x ≠ w x) (output : r y ≠ s y)
    (regular : ∀ z, twice (v z) (r z) (s z))
    (gap : ∀ z, w z ≠ v z → v z ≠ r z → (hit (r z) (v z) = s z ↔ hit (r z) (v z) = w z)) :
    ∀ z, r z = w z ∧ s z = v z := by
  have copy (z : X) := copies (v z) (r z) (s z) (regular z)
  have cover3 (z : X) : v z - w z = 0 ∨ r z - v z = 0 ∨ r z - w z = 0 := by
    simp only [sub_eq_zero]
    apply skips
    have H := gap z
    rw [copy z] at H
    exact H
  have out : r y ≠ v y := by rw [← copy y]; exact output
  have same := cover _ _ _ (difference hv hw) (difference hr hv) (difference hr hw)
      x y (sub_ne_zero.mpr input) (sub_ne_zero.mpr out) cover3
  exact fun z => ⟨sub_eq_zero.mp (same z), copy z⟩

/-- The closed three-value update on the slice following the reply. -/
def shift (x : F × F × F) : F × F × F := (hit x.2.2 x.1, x.1, x.2.1)
def inv (x : F × F × F) : F × F × F := (x.2.1, x.2.2, hit x.2.1 x.1)

theorem inverse : ∀ x : F × F × F, inv (shift x) = x ∧ shift (inv x) = x := by decide

theorem difference_update : ∀ u v w : F, hit w u - u = (u - v) + (v - w) := by decide

theorem next_silent : ∀ u w : F, hit w u = u ↔ u = w := by decide

end CfD.Leaf
