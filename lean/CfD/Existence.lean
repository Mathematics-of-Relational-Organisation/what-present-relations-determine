module

public import CfD.Observation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Defs

/-! No witnesses of actuality are assumed for a bare type. The existence
statement is a hypothesis. An observation is a separate map. -/

@[expose] public section

namespace CfD.Existence

variable {X S O : Type*}

def present (E : X → Prop) : Prop := ∃ x, E x
def emptyAt (E : X → Prop) : Prop := ∀ x, ¬ E x

theorem excludes (E : X → Prop) (p : present E) : ¬ emptyAt E := by
  obtain ⟨x, h⟩ := p
  exact fun n => n x h

theorem empty_iff (E : X → Prop) : emptyAt E ↔ ¬ present E :=
  ⟨fun n p => excludes E p n, fun h x e => h ⟨x, e⟩⟩

/-- Any freely added datum is unconstrained when the only premise
is actuality somewhere on a fixed carrier. -/
theorem free_extension {D : Type*} (E : X → Prop) (p : present E) (test : D → Prop) :
    (∀ d, present E → test d) ↔ ∀ d, test d :=
  ⟨fun h d => h d p, fun h d _ => h d⟩

theorem silent_singleton : ∃ (E : Unit → Prop) (R : Unit → Unit → Prop) (F : Unit → Unit),
    present E ∧ (∀ x y, ¬ R x y) ∧ (∀ x, F x = x) ∧ (∀ x y : Unit, x = y) :=
  ⟨fun _ => True, fun _ _ => False, id, ⟨(), trivial⟩, fun _ _ h => h,
   fun _ => rfl, fun _ _ => Subsingleton.elim _ _⟩

/-- Existence at one slice need not hold at another in an arbitrary comparison. -/
theorem two_slices : ∃ E : Bool → Unit → Prop, present (E false) ∧ emptyAt (E true) :=
  ⟨fun s _ => s = false, ⟨(), rfl⟩, fun _ h => Bool.noConfusion h⟩

theorem no_shared_witness : ∃ E : Bool → Bool → Prop,
    (∀ s, present (E s)) ∧ ¬∃ x, ∀ s, E s x := by
  refine ⟨fun s x => s = x, fun s => ⟨s, rfl⟩, ?_⟩
  rintro ⟨x, h⟩
  exact Bool.noConfusion ((h false).trans (h true).symm)

def closed (E : S → Prop) (R : S → S → Prop) : Prop :=
  ∀ x y, R x y → E x → E y

theorem unrestricted (E : S → Prop) (p : present E) :
    (∀ R, closed E R) ↔ ∀ s, E s := by
  obtain ⟨a, ea⟩ := p
  exact ⟨fun h s => h (fun _ _ => True) a s trivial ea, fun h _ _ y _ _ => h y⟩

theorem merge : ∃ (E : Bool → Prop) (F : Bool → Bool), present E ∧
    (∀ x, E x) ∧ closed E (fun x y => F x = y) ∧ ¬ Function.Injective F := by
  refine ⟨fun _ => True, fun _ => true, ⟨true, trivial⟩, fun _ => trivial,
    fun _ _ _ _ => trivial, ?_⟩
  intro h
  have e : false = true := h rfl
  exact Bool.noConfusion e

/-- Existence itself can be decided from a response exactly when it is
constant on each fibre. This is a factorization, without any assertion
that the classifier is implemented inside the formation. -/
theorem factor (E : X → Prop) (read : X → O) :
    (∃ q : O → Prop, ∀ x, q (read x) ↔ E x) ↔
    ∀ x y, read x = read y → (E x ↔ E y) := by
  constructor
  · rintro ⟨q, h⟩ x y e
    rw [← h x, ← h y, e]
  · intro h
    obtain ⟨d, hd⟩ := (Profiles.factor_iff read E).mpr (fun x y e => propext (h x y e))
    refine ⟨fun o => ∃ ho : o ∈ Set.range read, d ⟨o, ho⟩, ?_⟩
    intro x
    rw [← hd x]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨⟨x, rfl⟩, hx⟩⟩

theorem blind (J : Type*) : ∃ (E : Bool → Prop) (read : Bool → J → Unit),
    present E ∧ E true ∧ ¬ E false ∧ read true = read false :=
  ⟨fun x => x = true, fun _ _ => (), ⟨true, rfl⟩, rfl, fun h => Bool.noConfusion h, rfl⟩

/-- A numerical score depending only on presence cannot be additive
on two jointly present contributions unless it vanishes. -/
theorem status_additive {A : Type*} [AddGroup A] (f : Prop → A)
    (split : ∀ p q, f (p ∨ q) = f p + f q) (p : Prop) : f p = 0 := by
  have h := split p p
  rw [or_self] at h
  exact add_left_cancel (by rw [add_zero]; exact h : f p + 0 = f p + f p) |>.symm

end CfD.Existence
