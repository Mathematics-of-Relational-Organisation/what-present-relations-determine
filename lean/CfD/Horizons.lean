module

public import CfD.Profiles
public import CfD.History

/-! Matching move reports in finite permutation systems (§2).
With wholly hidden moves a forecast of every held form gives recall (§8). -/

@[expose] public section

namespace CfD.Horizons
open CfD.Profiles CfD.History

variable {X I A Y O : Type*}

/-- All finite words are allowed. Individual letters may have identical reports. -/
def Match (step : I → X → X) (label : I → A) (q : X → Y) (x y : X) : Prop :=
  ∀ u v : List I, u.map label = v.map label → response step q x u = response step q y v

section Earlier
variable {b : I → X → X} {e : X → K}

/-- If readings from two starts match at each depth, the forms preceding
the last strictly earlier changes must match, even with unequal word choices. -/
theorem same_before {x y : X} {p q : K} (hx : Before b e x p) (hy : Before b e y q)
    (h : ∀ u v : List I, u.length = v.length →
      response b e x u = response b e y v) : p = q := by
  induction hx generalizing y q with
  | hit i j x diff =>
    cases hy with
    | hit k l y _ => exact h [i,j] [k,l] rfl
    | skip k l y same _ =>
      exact (diff (((h [i] [k] rfl).trans same).trans (h [i,j] [k,l] rfl).symm)).elim
  | skip i j x same _ ih =>
    cases hy with
    | hit k l y diff =>
      exact (diff (((h [i] [k] rfl).symm.trans same).trans (h [i,j] [k,l] rfl))).elim
    | skip k l y _ older =>
      exact ih older (fun u v eq => h (i::u) (k::v) (by simp only [List.length_cons,eq]))

/-- At a live state in a finite permutation system there is always at least
one earlier change. Follow the same predecessor repeatedly. -/
theorem before_exists [Finite X] (a : I) (bij : Function.Bijective (b a)) (x : X)
    (live : e x ≠ e (b a x)) : ∃ p, Before b e x p := by
  obtain ⟨z,hz⟩ := bij.surjective x
  have start : ∃ p, Before b e z p :=
    ⟨_, .hit a a z (by rw [hz]; exact live)⟩
  have closed : ∀ y, (∃ p, Before b e (b a y) p) → ∃ p, Before b e y p := by
    rintro y ⟨p,hp⟩
    by_cases h : e (b a y) = e (b a (b a y))
    · exact ⟨p, .skip a a y h hp⟩
    · exact ⟨_, .hit a a y h⟩
  rw [← hz]
  exact reflect_closed (b a) bij (fun y => ∃ p, Before b e y p) closed z start

end Earlier

variable [Finite X] (f : I → Equiv.Perm X) (label : I → A) (q : X → Y)

theorem backwards {x y : X} (h : Match (fun i => f i) label q x y) :
    Match (fun i => (f i).symm) label q x y := by
  let R : X × X → Prop := fun z => Match (fun i => f i) label q z.1 z.2
  have stable (i j : I) (same : label i = label j) (z : X × X) (hz : R z) :
      R ((f i).symm z.1, (f j).symm z.2) := by
    let g := (f i).prodCongr (f j)
    have forward (p : X × X) (hp : R p) : R (g p) := by
      intro u v eq
      exact hp (i :: u) (j :: v) (by simp only [List.map_cons, same, eq])
    have closed (p : X × X) (hp : R (g.symm p)) : R p := by
      simpa only [Equiv.apply_symm_apply] using forward (g.symm p) hp
    exact reflect_closed g.symm g.symm.bijective R closed z hz
  intro u
  induction u generalizing x y with
  | nil =>
    intro v e
    cases v with
    | nil => exact h [] [] rfl
    | cons => cases e
  | cons i u ih =>
    intro v e
    cases v with
    | nil => cases e
    | cons j v =>
      simp only [List.map_cons, List.cons.injEq] at e
      exact ih (x := (f i).symm x) (y := (f j).symm y) (stable i j e.1 (x,y) h) v e.2

/-- Equal reports on any two launches, including different launches.
The reports of backwards moves are read in backwards traversal order. -/
theorem matched_words (x y : X) :
    Match (fun i => f i) label q x y ↔ Match (fun i => (f i).symm) label q x y :=
  ⟨backwards f label q, backwards (fun i => (f i).symm) label q⟩

theorem determined_iff (obs : X → O) :
    Determined (fun i => f i) label q obs ↔
    Determined (fun i => (f i).symm) label q obs := by
  constructor
  · exact fun h x y e => (matched_words f label q x y).mp (h x y e)
  · exact fun h x y e => (matched_words f label q x y).mpr (h x y e)

/-- Every point in one observation fibre can be compared without giving
the reader the exact current state. No label other than step count is given. -/
theorem same_earlier (e : X → K) {x y : X} {p r : K}
    (h : Match (fun i => f i) (fun _ => ()) e x y)
    (hx : Before (fun i => (f i).symm) e x p)
    (hy : Before (fun i => (f i).symm) e y r) : p = r := by
  have past := backwards f (fun _ => ()) e h
  exact same_before hx hy
    (fun u v len => past u v (by rw [List.map_const', List.map_const', len]))

/-- Agreement on the held form at each forward horizon at one live state
forces existence and uniqueness of the earlier form in the sense of 4.1. -/
theorem prediction_forces_recall (e : X → K) (a : I)
    (x : X) (pred : Match (fun i => f i) (fun _ => ()) e x x) (live : e x ≠ e ((f a).symm x)) :
    ∃! p, Before (fun i => (f i).symm) e x p := by
  obtain ⟨p,hp⟩ := before_exists (b := fun i => (f i).symm) a (f a).symm.bijective x live
  exact ⟨p,hp,fun _ hq => same_earlier f e pred hq hp⟩

/-- For the historical interpretation use the common calibration of §4.
The empty word is included, so the report determines the present form as well. -/
theorem report_recalls (e : X → K) (obs : X → O) (a : I)
    (h : Determined (fun i => f i) (fun _ => ()) e obs) :
    ∃ d : O → Prop, ReadsForms (fun i => (f i).symm) e a (fun x => d (obs x)) := by
  let b : I → X → X := fun i => (f i).symm
  refine ⟨fun z => ∃ y, obs y = z ∧ Before b e y (e y), ?_⟩
  intro x v _ hv
  constructor
  · rintro ⟨y, eq, hy⟩
    have now : e x = e y := h x y eq.symm [] [] rfl
    exact now.trans (same_earlier f e (h y x eq) hy hv)
  · intro eq
    exact ⟨x, rfl, eq.symm ▸ hv⟩

end CfD.Horizons
