module

public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate

/-! A single kind of contact, with admissible runs closed under shortening.
Both compared histories and the separating suffix are required to be occupied. -/

@[expose] public section

namespace CfD.Unary

def Down (p : ℕ → Prop) : Prop := ∀ {i j}, i ≤ j → p j → p i

def Same (p : ℕ → Prop) (i j : ℕ) : Prop :=
  ∀ k, 0 < k → (p (i + k) ↔ p (j + k))

def Contrast (p : ℕ → Prop) : Prop :=
  ∃ i j, 0 < i ∧ 0 < j ∧ p i ∧ p j ∧ ¬Same p i j

variable {p : ℕ → Prop}

theorem unbounded (d : Down p) (h : ∀ n, ∃ k, n ≤ k ∧ p k) :
    ∀ i j, Same p i j := by
  have all : ∀ i, p i := fun i => by
    obtain ⟨k, le, hk⟩ := h i
    exact d le hk
  exact fun i j k _ => iff_of_true (all _) (all _)

theorem first_failure (d : Down p) (a : p 0) (fail : ∃ n, ¬p n) :
    ∃ b, ∀ n, p n ↔ n ≤ b := by
  classical
  let u := Nat.find fail
  have bad : ¬p u := Nat.find_spec fail
  have pos : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h] at bad; exact bad a)
  refine ⟨u - 1, fun n => ⟨fun good => ?_, fun le => ?_⟩⟩
  · by_contra h
    exact bad (d (by omega) good)
  · by_contra h
    have lt : u ≤ n := Nat.find_min' fail h
    omega

theorem shortest (b i j : ℕ) (ij : i < j) (jb : j ≤ b)
    (h : ∀ n, p n ↔ n ≤ b) :
    (p (i + (b + 1 - j)) ∧ ¬p (j + (b + 1 - j))) ∧
      ∀ k, k < b + 1 - j → p (i + k) ∧ p (j + k) := by
  constructor
  · rw [h, h]
    omega
  · intro k hk
    rw [h, h]
    omega

theorem exact_roles (b : ℕ) (h : ∀ n, p n ↔ n ≤ b)
    (i j : ℕ) (a : p i) (c : p j) : Same p i j ↔ i = j := by
  rw [h] at a c
  constructor
  · intro e
    rcases lt_trichotomy i j with lt | eq | gt
    · obtain ⟨y, n⟩ := (shortest b i j lt c h).1
      exact False.elim (n ((e _ (by omega)).mp y))
    · exact eq
    · obtain ⟨y, n⟩ := (shortest b j i gt a h).1
      exact False.elim (n ((e _ (by omega)).mpr y))
  · rintro rfl k _
    exact Iff.rfl

theorem contrast_iff (d : Down p) :
    Contrast p ↔ p 2 ∧ ∃ n, ¬p n := by
  constructor
  · rintro ⟨i, j, hi, hj, a, c, ne⟩
    constructor
    · by_contra bad
      have : i = j := by
        have x : ¬2 ≤ i := fun le => bad (d le a)
        have y : ¬2 ≤ j := fun le => bad (d le c)
        omega
      subst j
      exact ne (fun _ _ => Iff.rfl)
    · by_contra h
      have all : ∀ n, p n := by simpa using h
      exact ne (fun _ _ => iff_of_true (all _) (all _))
  · rintro ⟨a, fail⟩
    obtain ⟨b, h⟩ := first_failure d (d (by decide) a) fail
    have b2 := (h 2).mp a
    refine ⟨b - 1, b, by omega, by omega, (h _).mpr (by omega), (h _).mpr le_rfl, ?_⟩
    intro e
    have q := e 1 (by decide)
    rw [h, h] at q
    omega

/-- Any representation predicting all positive continuations must separate these roles. -/
theorem state_injective {S : Type*} {b : ℕ} (h : ∀ n, p n ↔ n ≤ b)
    (state : ℕ → S) (predict : S → ℕ → Prop)
    (ok : ∀ i, 0 < i → p i → ∀ k, 0 < k → (predict (state i) k ↔ p (i + k)))
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (a : p i) (c : p j)
    (eq : state i = state j) : i = j := by
  apply (exact_roles b h i j a c).mp
  intro k hk
  rw [← ok i hi a k hk, ← ok j hj c k hk, eq]

theorem singleton_silent {X Y : Type*} [Subsingleton X]
    (f : X → X) (r : X → Y) (x y : X) (i j : ℕ) :
    r (f^[i] x) = r (f^[j] y) := by
  exact congrArg r (Subsingleton.elim _ _)

end CfD.Unary
