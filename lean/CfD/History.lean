module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

/-! The most recent *strictly earlier* change. Every constructor adds a genuine
edge. A silent cycle with no change cannot create evidence by recursion. -/

@[expose] public section

namespace CfD.History

abbrev K := ZMod 3
variable {X I : Type*} (back : I → X → X) (inc : X → K)

/-- The possible signed increments at the preceding nonsilent visit. -/
inductive Prior : X → K → Prop
  | hit (i : I) (x : X) (live : inc (back i x) ≠ 0) :
      Prior x (inc (back i x))
  | skip (i : I) (x : X) (quiet : inc (back i x) = 0) {p : K}
      (earlier : Prior (back i x) p) :
      Prior x p

def Recovers : Prop :=
  ∃ answer : X → Prop, ∀ x p, inc x ≠ 0 → Prior back inc x p →
    (answer x ↔ p + inc x = 0)

def UniquePast : Prop :=
  ∀ x p q, Prior back inc x p → Prior back inc x q → p = q

/-- A local consistency equation, tested on every possible incoming edge. -/
def Consistent (d : X → K) : Prop :=
  ∀ i x, d x = if inc (back i x) = 0 then d (back i x) else inc (back i x)

variable {back inc}

theorem prior_ne {x : X} {p : K} (h : Prior back inc x p) : p ≠ 0 := by
  induction h with
  | hit _ _ live => exact live
  | skip _ _ _ _ ih => exact ih

theorem certified {d : X → K} (ok : Consistent back inc d)
    {x : X} {p : K} (h : Prior back inc x p) : d x = p := by
  induction h with
  | hit i x live => rw [ok i x, ite_eq_right live]
  | skip i x quiet _ ih => rw [ok i x, ite_eq_left quiet, ih]

theorem recovers_of_consistent {d : X → K} (ok : Consistent back inc d) :
    Recovers back inc :=
  ⟨fun x => d x + inc x = 0, fun _ _ _ h => by simp only [certified ok h]⟩

/-- A subset closed under the inverse of a finite permutation is closed in
both directions. The proof uses an injection of the subset into itself. -/
theorem reflect_closed [Finite X] (f : X → X) (bij : Function.Bijective f)
    (P : X → Prop) (h : ∀ x, P (f x) → P x) (x : X) (px : P x) : P (f x) := by
  let g := Equiv.ofBijective f bij
  let a : Subtype P → Subtype P := fun y =>
    ⟨g.symm y, h _ (by change P (g (g.symm y)); rw [g.apply_symm_apply]; exact y.property)⟩
  have inj : Function.Injective a :=
    fun _ _ e => Subtype.ext (g.symm.injective (congrArg Subtype.val e))
  obtain ⟨y, e⟩ := Finite.surjective_of_injective inj ⟨x, px⟩
  have eq : g.symm y = x := congrArg Subtype.val e
  change P (g x)
  rw [← eq, g.apply_symm_apply]
  exact y.property

def Conflict (back : I → X → X) (inc : X → K) (x : X) : Prop :=
  ∃ p q, Prior back inc x p ∧ Prior back inc x q ∧ p ≠ q

/-- If two preceding increments disagree at silence, the disagreement can
be continued to a live point. Finiteness lets us prove this backwards. -/
theorem unique_of_recovers [Finite X] (bij : ∀ i, Function.Bijective (back i))
    (ans : Recovers back inc) : UniquePast back inc := by
  obtain ⟨test, ht⟩ := ans
  have silent (x : X) (bad : Conflict back inc x) : inc x = 0 := by
    obtain ⟨p, q, hp, hq, ne⟩ := bad
    by_contra live
    have agree := (ht x p live hp).symm.trans (ht x q live hq)
    have sign : ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        (a + c = 0 ↔ b + c = 0) → a = b := by decide
    exact ne (sign p q _ (prior_ne hp) (prior_ne hq) live agree)
  have backBad (i : I) (x : X) : Conflict back inc x → Conflict back inc (back i x) := by
    apply reflect_closed (back i) (bij i)
    intro z bad
    have quiet := silent _ bad
    obtain ⟨p, q, hp, hq, ne⟩ := bad
    exact ⟨p, q, .skip i z quiet hp, .skip i z quiet hq, ne⟩
  have impossible {x : X} {p : K} (hp : Prior back inc x p) : ¬Conflict back inc x := by
    induction hp with
    | hit i x live => exact fun bad => live (silent _ (backBad i x bad))
    | skip i x _ _ ih => exact fun bad => ih (backBad i x bad)
  intro x p q hp hq
  by_contra ne
  exact impossible hp ⟨p, q, hp, hq, ne⟩

theorem certificate_of_unique [Finite X] (bij : ∀ i, Function.Bijective (back i))
    (h : UniquePast back inc) :
    ∃ d, Consistent back inc d := by
  classical
  let d (x : X) : K := if a : ∃ p, Prior back inc x p then a.choose else 0
  have read {x : X} {p : K} (hp : Prior back inc x p) : d x = p := by
    have a : ∃ q, Prior back inc x q := ⟨p, hp⟩
    simp only [d, dite_eq_left a]
    exact h x _ _ a.choose_spec hp
  refine ⟨d, fun i x => ?_⟩
  split
  next quiet =>
    by_cases a : ∃ p, Prior back inc (back i x) p
    · exact (read (.skip i x quiet a.choose_spec)).trans (read a.choose_spec).symm
    · -- A state with a silent predecessor on a silent orbit may have other
      -- predecessors. In the finite reversible case the same orbit must return.
      have none : ¬∃ p, Prior back inc x p := by
        intro ex
        apply a
        apply reflect_closed (back i) (bij i) (fun z => ∃ p, Prior back inc z p) _ x ex
        intro z hz
        by_cases e : inc (back i z) = 0
        · exact ⟨_, .skip i z e hz.choose_spec⟩
        · exact ⟨_, .hit i z e⟩
      simp [d, a, none]
  next live => exact read (.hit i x live)

theorem decoder_iff [Finite X] (bij : ∀ i, Function.Bijective (back i)) :
    Recovers back inc ↔ ∃ d, Consistent back inc d :=
  ⟨fun h => certificate_of_unique bij (unique_of_recovers bij h),
    fun ⟨_, ok⟩ => recovers_of_consistent ok⟩

/-- The earlier form is defined directly from the sequence of held forms,
independently of the signed calculation. -/
inductive Before (b : I → X → X) (e : X → K) : X → K → Prop
  | hit (i j : I) (x : X) (change : e (b i x) ≠ e (b j (b i x))) :
      Before b e x (e (b j (b i x)))
  | skip (i j : I) (x : X) (still : e (b i x) = e (b j (b i x))) {v : K}
      (earlier : Before b e (b i x) v) : Before b e x v

variable {e : X → K}

theorem from_forms (cal : ∀ i x, inc x = e x - e (back i x)) {x : X} {v : K}
    (h : Before back e x v) : Prior back inc x (e x - inc x - v) := by
  induction h with
  | hit i j x change =>
    have live : inc (back i x) ≠ 0 := by rw [cal j]; exact sub_ne_zero.mpr change
    rw [cal i x, sub_sub_cancel, ← cal j]
    exact .hit i x live
  | skip i j x still earlier ih =>
    have quiet : inc (back i x) = 0 := by rw [cal j, still, sub_self]
    rw [cal i x, sub_sub_cancel]
    rw [quiet, sub_zero] at ih
    exact .skip i x quiet ih

theorem to_forms (base : I) (cal : ∀ i x, inc x = e x - e (back i x))
    {x : X} {p : K} (h : Prior back inc x p) :
    Before back e x (e x - inc x - p) := by
  induction h with
  | hit i x live =>
    rw [cal i x, sub_sub_cancel, cal base (back i x), sub_sub_cancel]
    exact .hit i base x (by rw [cal base] at live; exact sub_ne_zero.mp live)
  | skip i x quiet earlier ih =>
    rw [cal i x, sub_sub_cancel]
    rw [quiet, sub_zero] at ih
    exact .skip i base x (by rw [cal base] at quiet; exact sub_eq_zero.mp quiet) ih

theorem return_meaning (base : I) (cal : ∀ i x, inc x = e x - e (back i x))
    (x : X) : Before back e x (e x) ↔ Prior back inc x (-inc x) := by
  constructor
  · intro h
    have eq : ∀ a b : K, a - b - a = -b := by decide
    simpa only [eq] using from_forms cal h
  · intro h
    simpa only [sub_neg_eq_add, sub_add_cancel] using to_forms base cal h

/-- Correctness on *every* past, expressed without increments in the answer.
The quantifier over forms rules out recovering merely one possible return. -/
def ReadsForms (b : I → X → X) (e : X → K) (base : I) (answer : X → Prop) : Prop :=
  ∀ x v, e x ≠ e (b base x) → Before b e x v → (answer x ↔ e x = v)

theorem reads_forms_iff (base : I) (cal : ∀ i x, inc x = e x - e (back i x))
    (answer : X → Prop) :
    ReadsForms back e base answer ↔
      ∀ x p, inc x ≠ 0 → Prior back inc x p → (answer x ↔ p + inc x = 0) := by
  have live (x : X) : inc x ≠ 0 ↔ e x ≠ e (back base x) := by
    rw [cal base, sub_ne_zero]
  constructor
  · intro h x p hx hp
    rw [h x _ ((live x).mp hx) (to_forms base cal hp)]
    exact (show ∀ a b c : K, a = a - b - c ↔ c + b = 0 by decide) _ _ _
  · intro h x v hx hv
    rw [h x _ ((live x).mpr hx) (from_forms cal hv)]
    exact (show ∀ a b c : K, a - b - c + b = 0 ↔ a = c by decide) _ _ _

theorem recovery_from_forms (base : I) (cal : ∀ i x, inc x = e x - e (back i x)) :
    (∃ answer, ReadsForms back e base answer) ↔ Recovers back inc :=
  exists_congr (reads_forms_iff base cal)

end CfD.History
