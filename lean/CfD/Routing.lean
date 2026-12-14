module

public import Mathlib.Logic.Relation

/-! Recovering source and target roles from a complete table of joins. -/

@[expose] public section

namespace CfD.Routing
variable {A B : Type*} {C : A → A → Prop} {a b c d : A}

def rectangle (C : A → A → Prop) :=
  ∀ ⦃x y u v⦄, C x u → C y u → C x v → C y v

def future (C : A → A → Prop) (x : A) := C x

def pred (C : A → A → Prop) := ∀ x, ∃ y, C y x

theorem rectangle_of_roles (s t : A → B) (fits : ∀ x y, C x y ↔ t x = s y) :
    rectangle C := by
  intro x y u v h k r
  exact (fits y v).mpr (((fits y u).mp k).trans (((fits x u).mp h).symm.trans
    ((fits x v).mp r)))

theorem equal_future (h : rectangle C) (i : C a c) (j : C b c) :
    future C a = future C b :=
  funext fun _ => propext ⟨h i j, h j i⟩

theorem recover_roles (p : pred C) :
    rectangle C ↔ ∃ s : A → (A → Prop), ∀ x y, C x y ↔ future C x = s y := by
  constructor
  · intro h
    let prev := fun y => Classical.choose (p y)
    have link : ∀ y, C (prev y) y := fun y => Classical.choose_spec (p y)
    refine ⟨fun y => future C (prev y), fun x y => ⟨fun w => equal_future h w (link y), ?_⟩⟩
    intro eq
    change future C x y
    rw [eq]
    exact link y
  · rintro ⟨s, h⟩
    exact rectangle_of_roles s (future C) h

theorem equality_of_roles (s t : A → B) (fits : ∀ x y, C x y ↔ t x = s y)
    (serial : ∀ x, ∃ y, C x y) : t a = t b ↔ future C a = future C b := by
  constructor
  · intro eq
    exact funext fun y => propext (by simp [future, fits, eq])
  · intro eq
    obtain ⟨y, i⟩ := serial a
    have k : future C b y := by rw [← eq]; exact i
    exact ((fits a y).mp i).trans ((fits b y).mp k).symm

end CfD.Routing
