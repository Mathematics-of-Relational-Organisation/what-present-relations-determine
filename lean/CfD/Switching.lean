module

public import CfD.History
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi

/-! Ordered comparisons on a finite reversible system.
The hypotheses supply maps. They supply no retained answer or path label. -/

@[expose] public section

namespace CfD.Switching
open CfD.History

variable {X I : Type*} (B : X → X) (L : X → K)

/-- The rows start at the point supplied. To look strictly before x start at B x. -/
def row (n : ℕ) (x : X) : K := L (B^[n] x)

theorem row_succ (n : ℕ) (x : X) : row B L (n + 1) x = row B L n (B x) := rfl

def Quiet (n : ℕ) (x : X) := ∀ k < n, row B L k x = 0
def Stops (r : ℕ) := ∀ x, Quiet B L r x → row B L r x = 0

/-- A bounded fold. The initial value and each prefix have a specified length. -/
noncomputable def scan : ℕ → X → K :=
  Nat.rec (motive := fun _ => X → K) (fun _ => 0)
    (fun _ rest x => if L x = 0 then rest (B x) else L x)

theorem scan_succ (n : ℕ) (x : X) :
    scan B L (n + 1) x = if L x = 0 then scan B L n (B x) else L x := rfl

theorem finite_stop [Finite X] : ∃ r, Stops B L r := by
  obtain ⟨a, b, d, eq⟩ := Finite.exists_ne_map_eq_of_infinite (row B L)
  rcases lt_or_gt_of_ne d with ab | ba
  · exact ⟨b, fun x h => (congrFun eq x).symm.trans (h a ab)⟩
  · exact ⟨a, fun x h => (congrFun eq x).trans (h b ba)⟩

variable {B L}

theorem quiet_shift {n : ℕ} {x : X} (h : Quiet B L (n + 1) x) :
    Quiet B L n (B x) := fun k hk => h (k + 1) (Nat.succ_lt_succ hk)

theorem quiet_cons {n : ℕ} {x : X} (hz : L x = 0) (h : Quiet B L n (B x)) :
    Quiet B L (n + 1) x := by
  rintro (_|k) hk
  · exact hz
  · exact h k (Nat.lt_of_succ_lt_succ hk)

theorem extend_scan (r : ℕ) (x : X)
    (h : Quiet B L r x → row B L r x = 0) :
    scan B L (r + 1) x = scan B L r x := by
  induction r generalizing x with
  | zero =>
    have hz : L x = 0 := h (fun k hk => (Nat.not_lt_zero k hk).elim)
    rw [scan_succ, ite_eq_left hz]; rfl
  | succ n ih =>
    change (if L x = 0 then scan B L (n + 1) (B x) else L x) =
      (if L x = 0 then scan B L n (B x) else L x)
    by_cases hz : L x = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact ih _ (fun t => h (quiet_cons hz t))
    · rw [ite_eq_right hz, ite_eq_right hz]

theorem scan_equal {r : ℕ} {x y : X}
    (h : ∀ n < r, Quiet B L n x → row B L n y = row B L n x) :
    scan B L r y = scan B L r x := by
  induction r generalizing x y with
  | zero => rfl
  | succ n ih =>
    have e : L y = L x := h 0 (Nat.succ_pos _) (fun k hk => (Nat.not_lt_zero k hk).elim)
    change (if L y = 0 then scan B L n (B y) else L y) =
      (if L x = 0 then scan B L n (B x) else L x)
    rw [e]
    by_cases hz : L x = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact ih fun k hk t => h (k + 1) (Nat.succ_lt_succ hk) (quiet_cons hz t)
    · rw [ite_eq_right hz, ite_eq_right hz]

variable (b : I → X → X) (a : I) (L : X → K)

/-- Pointwise form of the row test, with the first n comparison rows zero. -/
def Test (r : ℕ) : Prop :=
  ∀ n < r, ∀ i x, Quiet (b a) L n (b a x) →
    row (b a) L n (b i x) = row (b a) L n (b a x)

variable {b a L}

theorem scan_consistent {r : ℕ} (stop : Stops (b a) L r) (ok : Test b a L r) :
    Consistent b L (fun x => scan (b a) L r (b a x)) := by
  intro i x
  have e := scan_equal (x := b a x) (y := b i x) (fun n hn => ok n hn i x)
  exact e.symm.trans (extend_scan r (b i x) (stop _)).symm

/-- Following the first edge by repetitions of the reference route is an
admissible history. The last increment is derived from those edges. -/
theorem witness (a i : I) (x : X) (n : ℕ)
    (empty : Quiet (b a) L n (b i x)) (nz : row (b a) L n (b i x) ≠ 0) :
    Prior b L x (row (b a) L n (b i x)) := by
  induction n generalizing i x with
  | zero => exact .hit i x nz
  | succ n ih =>
    exact .skip i x (empty 0 (Nat.succ_pos _)) (ih a _ (quiet_shift empty) nz)

theorem reverse_quiet {n : ℕ} (ok : Test b a L n) (i : I) (x : X)
    (q : Quiet (b a) L n (b i x)) : Quiet (b a) L n (b a x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    exact (ok k hk i x (fun j hj => ih j hj (lt_trans hj hk))).symm.trans (q k hk)

section Additive
variable [Add X]

def Additive {Y : Type*} [Add Y] (f : X → Y) := ∀ x y, f (x + y) = f x + f y

theorem row_add (hb : Additive B) (hl : Additive L) (n : ℕ) :
    Additive (row B L n) := by
  induction n with
  | zero => exact hl
  | succ n ih =>
    intro x y
    simp only [row_succ, hb x y, ih (B x) (B y)]

set_option synthInstance.maxSize 3000 in
/-- Two ternary additive rows, nonzero somewhere on the same additive
domain, are equal there if they agree wherever both are nonzero. -/
theorem agree_rows (P : X → Prop) (f g : X → K)
    (closed : ∀ x y, P x → P y → P (x + y)) (hf : Additive f) (hg : Additive g)
    (both : ∀ z, P z → f z ≠ 0 → g z ≠ 0 → f z = g z)
    (available : (∃ z, P z ∧ f z ≠ 0) ↔ ∃ z, P z ∧ g z ≠ 0) :
    ∀ z, P z → f z = g z := by
  have lemma3 : ∀ u v s : K, s ≠ 0 →
      (u ≠ 0 → v ≠ 0 → u = v) →
      (u + s ≠ 0 → v + s ≠ 0 → u + s = v + s) →
      (u + s + s ≠ 0 → v + s + s ≠ 0 → u + s + s = v + s + s) → u = v := by
    decide
  intro z pz
  by_cases nz : f z ≠ 0 ∨ g z ≠ 0
  · obtain ⟨y, py, fy⟩ : ∃ y, P y ∧ f y ≠ 0 :=
      nz.elim (fun h => ⟨z, pz, h⟩) (fun h => available.mpr ⟨z, pz, h⟩)
    obtain ⟨w, pw, fw, gw⟩ : ∃ w, P w ∧ f w ≠ 0 ∧ g w ≠ 0 := by
      obtain ⟨v, pv, gv⟩ := available.mp ⟨_, py, fy⟩
      by_cases gy : g y = 0
      · by_cases fv : f v = 0
        · exact ⟨y + v, closed _ _ py pv, by rw [hf, fv, add_zero]; exact fy,
            by rw [hg, gy, zero_add]; exact gv⟩
        · exact ⟨v, pv, fv, gv⟩
      · exact ⟨y, py, fy, gy⟩
    have equal := both w pw fw gw
    refine lemma3 _ _ _ fw (both z pz) ?_ ?_
    · simpa only [hf z w, hg z w, ← equal] using both (z + w) (closed _ _ pz pw)
    · simpa only [hf (z + w) w, hg (z + w) w, hf z w, hg z w, ← equal] using
        both (z + w + w) (closed _ _ (closed _ _ pz pw) pw)
  · simp only [not_or, not_not] at nz
    exact nz.1.trans nz.2.symm

end Additive
section Necessity
variable [Add X] [Finite X]

theorem necessary (a : I) (perm : ∀ i, Function.Bijective (b i))
    (hb : ∀ i, Additive (b i)) (hl : Additive L)
    (ans : Recovers b L) (r : ℕ) : Test b a L r := by
  have unique := unique_of_recovers perm ans
  induction r with
  | zero => exact fun n hn => (Nat.not_lt_zero n hn).elim
  | succ n ih =>
    intro k hk i x qx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | eq
    · exact ih k lt i x qx
    subst k
    let P := fun z => Quiet (b a) L n (b a z)
    let f := fun z => row (b a) L n (b i z)
    let g := fun z => row (b a) L n (b a z)
    have qa (z : X) (q : P z) : Quiet (b a) L n (b i z) :=
      fun j hj => (ih j hj i z (fun k hk => q k (lt_trans hk hj))).trans (q j hj)
    have closed : ∀ y z, P y → P z → P (y + z) := by
      intro y z hy hz j hj
      rw [hb a, row_add (hb a) hl j, hy j hj, hz j hj, zero_add]
    have hf : Additive f := by
      intro y z
      unfold f
      rw [hb i, row_add (hb a) hl n]
    have hg : Additive g := by
      intro y z
      unfold g
      rw [hb a, row_add (hb a) hl n]
    refine agree_rows P f g closed hf hg ?_ ?_ x qx
    · intro z hz fy gy
      exact unique _ _ _ (witness a i z n (qa z hz) fy) (witness a a z n hz gy)
    · constructor
      · rintro ⟨z, hz, nz⟩
        obtain ⟨y, ey⟩ := (perm a).2 (b i z)
        exact ⟨y, by unfold P; rw [ey]; exact qa z hz, by unfold g; rw [ey]; exact nz⟩
      · rintro ⟨z, hz, nz⟩
        obtain ⟨y, ey⟩ := (perm i).2 (b a z)
        exact ⟨y, reverse_quiet ih i y (by rw [ey]; exact hz), by unfold f; rw [ey]; exact nz⟩

/-- A finite test on current assignments, even when histories have no given bound. -/
theorem switching_iff (a : I) (perm : ∀ i, Function.Bijective (b i))
    (hb : ∀ i, Additive (b i)) (hl : Additive L) {r : ℕ} (stop : Stops (b a) L r) :
    Recovers b L ↔ Test b a L r :=
  ⟨fun ans => necessary a perm hb hl ans r,
    fun t => recovers_of_consistent (scan_consistent stop t)⟩

/-- A direct test of the historical question using the held forms. -/
theorem historical_criterion (a : I) (perm : ∀ i, Function.Bijective (b i))
    (hb : ∀ i, Additive (b i)) (hl : Additive L) {r : ℕ} (stop : Stops (b a) L r)
    (e : X → K) (cal : ∀ i x, L x = e x - e (b i x)) :
    (∃ answer, ReadsForms b e a answer) ↔ Test b a L r :=
  (recovery_from_forms a cal).trans (switching_iff a perm hb hl stop)

end Necessity

/-- The baseline scan has an actual finite witness whenever its prefix
is not entirely silent. -/
theorem realized (a i : I) (x : X) (r : ℕ) (nz : ¬Quiet (b a) L r (b i x)) :
    Prior b L x (scan (b a) L r (b i x)) := by
  induction r generalizing i x with
  | zero => exact (nz (fun k hk => (Nat.not_lt_zero k hk).elim)).elim
  | succ n ih =>
    rw [scan_succ]
    split
    next q => exact .skip i x q (ih a _ (fun t => nz (quiet_cons q t)))
    next h => exact .hit i x h

theorem baseline_live [Finite X] (a : I) (perm : Function.Bijective (b a))
    {r : ℕ} (stop : Stops (b a) L r) (x : X) (live : L x ≠ 0) :
    Prior b L x (scan (b a) L r (b a x)) := by
  apply realized
  apply reflect_closed (b a) perm (fun z => ¬Quiet (b a) L r z)
  · intro z h q
    apply h
    apply quiet_shift
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | eq
    · exact q k lt
    · exact eq.symm ▸ stop z q
  · intro q
    cases r with
    | zero => exact live (stop x q)
    | succ n => exact live (q 0 (Nat.succ_pos _))

/-- The criterion applies at every finite horizon and every sequence of
route choices. Choices run from the most recent predecessor backwards. -/
def traceScan (b : I → X → X) (L : X → K) (is : List I) : X → K :=
  is.foldr (fun i rest x => if L (b i x) = 0 then rest (b i x) else L (b i x)) (fun _ => 0)

theorem trace_cons (i : I) (is : List I) (x : X) :
    traceScan b L (i::is) x =
      if L (b i x) = 0 then traceScan b L is (b i x) else L (b i x) := rfl

theorem any_path (a : I) (ok : ∀ r, Test b a L r) (is : List I) (x : X) :
    traceScan b L is x = scan (b a) L is.length (b a x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [trace_cons, List.length_cons, ih]
    exact scan_equal (r := is.length + 1) (B := b a) (x := b a x) (y := b i x)
      (fun n hn => ok _ n hn i x)

/-- The remaining problem for a restricted reader is exactly constancy of
the now computable bit on the fibres of its present observation. -/
theorem local_iff [Finite X] {O : Type*} (obs : X → O) (a : I)
    (perm : Function.Bijective (b a)) {r : ℕ} (stop : Stops (b a) L r)
    (ok : Test b a L r) :
    (∃ d : O → Prop, ∀ x p, L x ≠ 0 → Prior b L x p → (d (obs x) ↔ p + L x = 0)) ↔
    ∀ x y, L x ≠ 0 → L y ≠ 0 → obs x = obs y →
      (scan (b a) L r (b a x) + L x = 0 ↔ scan (b a) L r (b a y) + L y = 0) := by
  let value := fun x => scan (b a) L r (b a x)
  constructor
  · rintro ⟨d, hd⟩ x y hx hy eq
    rw [← hd x _ hx (baseline_live a perm stop x hx), eq,
      hd y _ hy (baseline_live a perm stop y hy)]
  · intro same
    refine ⟨fun o => ∃ y, L y ≠ 0 ∧ obs y = o ∧ value y + L y = 0, ?_⟩
    intro x p hx hp
    have eq : value x = p := certified (scan_consistent stop ok) hp
    rw [← eq]
    exact ⟨fun ⟨y, hy, e, h⟩ => (same y x hy hx e).mp h,
      fun h => ⟨x, hx, rfl, h⟩⟩

end CfD.Switching
