module

public import Mathlib.Data.List.Basic
public import CfD.Observation

/-! Recovery on represented data and renewal on reported steps.
The label of a step can discard part or all of the step's identity. -/

@[expose] public section

namespace CfD.Profiles
variable {X I A O R Y : Type*}

variable (step : I → X → X) (label : I → A) (q : X → Y) (obs : X → O)

def response (x : X) (w : List I) : Y := q (w.foldl (fun z i => step i z) x)

def Tracks (r : X → R) : Prop :=
  fibres r q ∧ ∀ i, fibres r (fun x => r (step i x))

def Determined : Prop :=
  ∀ x y, obs x = obs y → ∀ u v : List I, u.map label = v.map label →
    response step q x u = response step q y v

def Reader (r : X → R) : Prop :=
  fibres obs r ∧ fibres r q ∧
  ∀ x y, r x = r y → ∀ i j, label i = label j → r (step i x) = r (step j y)

theorem sufficient : Tracks step q (response step q) := by
  constructor
  · intro x y h
    exact congrFun h []
  · intro i x y h
    funext w
    exact congrFun h (i::w)

/-- The common induction for reported and fully observed executions. -/
theorem reader_predicts (r : X → R) (h : Reader step label q obs r) :
    Determined step label q obs := by
  have aux : ∀ u v : List I, u.map label = v.map label →
      ∀ x y, r x = r y → response step q x u = response step q y v := by
    intro u
    induction u with
    | nil =>
      rintro (_|⟨j, v⟩) he
      · exact h.2.1
      · cases he
    | cons i u ih =>
      rintro (_|⟨j, v⟩) he
      · cases he
      simp only [List.map_cons, List.cons.injEq] at he
      exact fun x y eq => ih v he.2 _ _ (h.2.2 x y eq i j he.1)
  exact fun x y eq u v he => aux u v he x y (h.1 x y eq)

theorem minimal (r : X → R) (ok : Tracks step q r) :
    fibres r (response step q) := by
  have h : Reader step id q r r :=
    ⟨fun _ _ e => e, ok.1, fun x y e i j hij => by
      change i = j at hij
      subst j
      exact ok.2 i x y e⟩
  exact fun x y e => funext fun w => reader_predicts step id q r r h x y e w w rfl

theorem least_reader (r : X → R) (h : Reader step label q obs r) :
    fibres r (response step q) :=
  minimal step q r ⟨h.2.1, fun i x y eq => h.2.2 x y eq i i rfl⟩

theorem present_iff (obs : X → O) :
    (∃ r : X → (List I → Y), fibres obs r ∧ Tracks step q r) ↔
      fibres obs (response step q) := by
  constructor
  · rintro ⟨r, seen, ok⟩ x y h
    exact minimal step q r ok x y (seen x y h)
  · exact fun h => ⟨_, h, sufficient step q⟩

/-- Compare launches, then each hidden substitution through every suffix. -/
theorem two_tests :
    Determined step label q obs ↔
    fibres obs (response step q) ∧ ∀ x i j, label i = label j →
      response step q (step i x) = response step q (step j x) := by
  constructor
  · intro h
    refine ⟨fun x y e => funext fun w => h x y e w w rfl, ?_⟩
    intro x i j e
    funext w
    exact h x x rfl (i :: w) (j :: w) (by simp only [List.map_cons, e])
  · rintro ⟨init, hidden⟩
    have stable := sufficient step q
    apply reader_predicts step label q obs (response step q)
    exact ⟨init, stable.1, fun x y eq i j e =>
      (stable.2 i x y eq).trans (hidden y i j e)⟩

theorem canonical_reader :
    Determined step label q obs ↔ Reader step label q obs (response step q) := by
  constructor
  · intro h
    refine ⟨(two_tests step label q obs).mp h |>.1, (sufficient step q).1, ?_⟩
    intro x y same i j e
    funext w
    exact (congrFun same (i :: w)).trans
      (h y y rfl (i :: w) (j :: w) (by simp only [List.map_cons, e]))
  · exact reader_predicts step label q obs _

/-- The unreported-route case still counts the number of attempts. -/
theorem route_iff :
    (∀ i j x, response step q (step i x) = response step q (step j x)) ↔
    ∀ x (w v : List I), w.length = v.length → response step q x w = response step q x v := by
  constructor
  · intro h x w v len
    have all := (two_tests step (Function.const I ()) q id).mpr
      ⟨fun _ _ e => congrArg (response step q) e, fun y i j _ => h i j y⟩
    exact all x x rfl w v (by rw [List.map_const, List.map_const, len])
  · intro h i j x
    funext w
    exact h x (i::w) (j::w) rfl

end CfD.Profiles
