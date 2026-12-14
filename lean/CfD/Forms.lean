module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic

/-! Conditional classification of deterministic responses when all names
of possible forms can be permuted independently of the law. -/

@[expose] public section

namespace CfD.Forms

variable {X : Type*} {L : X → X → X}

def Covariant (op : X → X → X) : Prop :=
  ∀ (σ : Equiv.Perm X) (a b : X), op (σ a) (σ b) = σ (op a b)

def Joint (op : X → X → X) : Prop :=
  (∃ a b r, op a r ≠ op b r) ∧ (∃ a r s, op a r ≠ op a s)

theorem transport {a b c d : X} (ab : a ≠ b) (cd : c ≠ d) :
    ∃ σ : Equiv.Perm X, σ a = c ∧ σ b = d := by
  classical
  let p := Equiv.swap a c
  have ha : p a = c := Equiv.swap_apply_left _ _
  have hb : c ≠ p b := ha ▸ p.injective.ne ab
  refine ⟨p.trans (Equiv.swap (p b) d), ?_, ?_⟩
  · change Equiv.swap (p b) d (p a) = c
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb cd]
  · exact Equiv.swap_apply_left _ _

/-- A value outside the inputs has to be the sole remaining form. -/
theorem outside (h : Covariant L) {a b : X} (u : L a b ≠ a) (v : L a b ≠ b)
    {z : X} (za : z ≠ a) (zb : z ≠ b) : L a b = z := by
  classical
  have e := h (Equiv.swap (L a b) z) a b
  rw [Equiv.swap_apply_of_ne_of_ne u.symm za.symm,
    Equiv.swap_apply_of_ne_of_ne v.symm zb.symm, Equiv.swap_apply_left] at e
  exact e

theorem diagonal_move (h : Covariant L) {a : X} (move : L a a ≠ a)
    {c d : X} (cd : c ≠ d) : L c c = d := by
  obtain ⟨σ, hc, hd⟩ := transport move.symm cd
  rw [← hc, h, hd]

theorem off_left (h : Covariant L) (dep : Joint L) {a b : X} (ab : a ≠ b) :
    L a b ≠ a := by
  intro left
  have off (x y : X) (ne : x ≠ y) : L x y = x := by
    obtain ⟨σ, hx, hy⟩ := transport ab ne
    rw [← hx, ← hy, h, left]
  by_cases pure : ∀ x, L x x = x
  · have pr (x y : X) : L x y = x := by
      by_cases e : x = y
      · rw [e, pure]
      · exact off x y e
    obtain ⟨x, y, z, ne⟩ := dep.2
    exact ne ((pr x y).trans (pr x z).symm)
  · obtain ⟨t, ht⟩ := not_forall.mp pure
    have pr (x y : X) : L x y = L y y := by
      by_cases e : x = y
      · rw [e]
      rw [off x y e, diagonal_move h ht (Ne.symm e)]
    obtain ⟨x, y, z, ne⟩ := dep.1
    exact ne ((pr x z).trans (pr y z).symm)

theorem off_right (h : Covariant L) (dep : Joint L) {a b : X} (ab : a ≠ b) :
    L a b ≠ b := by
  have f : Covariant (fun x y => L y x) := fun σ x y => h σ y x
  obtain ⟨u, v, w, e⟩ := dep.1
  obtain ⟨i, j, k, g⟩ := dep.2
  exact off_left f ⟨⟨j, k, i, g⟩, ⟨w, u, v, e⟩⟩ ab.symm

theorem diagonal (h : Covariant L) (dep : Joint L) (a : X) : L a a = a := by
  by_contra move
  change L a a ≠ a at move
  have ne := off_left h dep move.symm
  exact off_right h dep move.symm (outside h move move ne ne).symm

theorem third (h : Covariant L) (dep : Joint L) {a b z : X}
    (ab : a ≠ b) (za : z ≠ a) (zb : z ≠ b) : L a b = z :=
  outside h (off_left h dep ab) (off_right h dep ab) za zb

theorem three (h : Covariant L) (dep : Joint L) :
    ∃ a b c : X, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ ∀ z, z = a ∨ z = b ∨ z = c := by
  obtain ⟨a, b, r, ne⟩ := dep.1
  have ab : a ≠ b := fun e => ne (by rw [e])
  refine ⟨a, b, L a b, ab, off_left h dep ab, off_right h dep ab, fun z => ?_⟩
  by_cases za : z = a
  · exact .inl za
  by_cases zb : z = b
  · exact .inr (.inl zb)
  exact .inr (.inr (third h dep ab za zb).symm)

theorem involutive (h : Covariant L) (dep : Joint L) (a : X) :
    Function.Involutive (L a) := by
  intro b
  by_cases e : a = b
  · subst b
    simp only [diagonal h dep]
  exact third h dep (off_left h dep e).symm (Ne.symm e) (off_right h dep e).symm

theorem symmetric (h : Covariant L) (dep : Joint L) (a b : X) : L a b = L b a := by
  by_cases e : a = b
  · rw [e]
  exact third h dep e (off_right h dep (Ne.symm e)) (off_left h dep (Ne.symm e))

theorem coherence (h : Covariant L) (dep : Joint L) (a b r : X) :
    L a (L b r) = L (L a b) (L a r) := by
  let e : Equiv.Perm X := ⟨L a, L a, involutive h dep a, involutive h dep a⟩
  exact (h e b r).symm

theorem compare (h : Covariant L) (dep : Joint L) (a b r : X) :
    L b (L a r) = r ↔ a = b := by
  constructor
  · intro e
    have m := congrArg (L b) e
    rw [involutive h dep b (L a r), symmetric h dep a r, symmetric h dep b r] at m
    exact (involutive h dep r).injective m
  · rintro rfl
    exact involutive h dep a r

def op (a b : ZMod 3) : ZMod 3 := -a - b

theorem example_three : Covariant op ∧ Joint op := by
  have diag : ∀ a, op a a = a := by unfold op; decide
  have ne : ∀ a b, a ≠ b → op a b ≠ a ∧ op a b ≠ b := by unfold op; decide
  have left : ∀ a b c, a ≠ b → c ≠ a → c ≠ b → op a b = c := by unfold op; decide
  refine ⟨?_, ⟨⟨0, 1, 0, by unfold op; decide⟩, ⟨0, 0, 1, by unfold op; decide⟩⟩⟩
  intro σ a b
  by_cases ab : a = b
  · rw [ab, diag, diag]
  exact left _ _ _ (σ.injective.ne ab) (σ.injective.ne (ne a b ab).1)
    (σ.injective.ne (ne a b ab).2)

/-- A conserved additive score on the two label positions must be constant
on individual forms. The actor is retained here as a separate assumption. -/
theorem same_score {A : Type*} [AddGroup A] (h : Covariant L) (dep : Joint L)
    (v : X → A) (pres : ∀ a r, v a + v r = v a + v (L a r)) (x y : X) : v x = v y := by
  have g : L (L y x) x = y := by
    rw [symmetric h dep (L y x) x, symmetric h dep y x]
    exact involutive h dep x y
  have e := add_left_cancel (pres (L y x) x)
  rwa [g] at e

end CfD.Forms
