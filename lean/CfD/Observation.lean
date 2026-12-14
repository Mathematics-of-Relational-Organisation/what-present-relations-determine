module

public import Mathlib.Data.Set.Function

/-! Queries on an observed image. No temporal or algebraic structure is used. -/
@[expose] public section

namespace CfD.Profiles
variable {X I O R Y : Type*}

def fibres (obs : X → O) (q : X → Y) : Prop :=
  ∀ x y, obs x = obs y → q x = q y

/-- No value outside the image is required, even when the answer type is empty. -/
theorem factor_iff (obs : X → O) (q : X → Y) :
    (∃ d : Set.range obs → Y, ∀ x, d ⟨obs x, x, rfl⟩ = q x) ↔ fibres obs q := by
  constructor
  · rintro ⟨d, h⟩ x y eq
    exact (h x).symm.trans ((congrArg d (Subtype.ext eq)).trans (h y))
  · intro h
    exact ⟨fun z => q z.property.choose, fun x => h _ x (Classical.choose_spec
      (show ∃ y, obs y = obs x from ⟨x, rfl⟩))⟩

/-- Replacing the target by an injective response changes no information requirement. -/
theorem factor_injective (obs : X → O) (q : X → Y) (f : Y → R)
    (hf : Function.Injective f) :
    (∃ d : Set.range obs → R, ∀ x, d ⟨obs x, x, rfl⟩ = f (q x)) ↔ fibres obs q :=
  (factor_iff obs (fun x => f (q x))).trans
    ⟨fun h x y e => hf (h x y e), fun h x y e => congrArg f (h x y e)⟩

/-- The hidden realization can even change the type of state.
We require agreement on overlapping reports, including within each realization. -/
theorem common_decoder {P : I → Type*} (obs : ∀ i, P i → O) (q : ∀ i, P i → Y) :
    (∃ d : Set.range (fun z : Sigma P => obs z.1 z.2) → Y,
      ∀ i x, d ⟨obs i x, ⟨i, x⟩, rfl⟩ = q i x) ↔
    ∀ i j x y, obs i x = obs j y → q i x = q j y := by
  have f := factor_iff (fun z : Sigma P => obs z.1 z.2) (fun z => q z.1 z.2)
  constructor
  · rintro ⟨d, hd⟩ i j x y eq
    exact f.mp ⟨d, fun z => hd z.1 z.2⟩ ⟨i,x⟩ ⟨j,y⟩ eq
  · intro h
    obtain ⟨d, hd⟩ := f.mpr (fun x y => h x.1 y.1 x.2 y.2)
    exact ⟨d, fun i x => hd ⟨i,x⟩⟩

end CfD.Profiles
