module

public import CfD.Minimum

/-! The least stopping time gives exactly the free rows and last sign
used in the minimum-information theorem. -/

@[expose] public section

namespace CfD.Reduction
open CfD.History CfD.Dimension CfD.Switching CfD.Minimum

variable {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V) (L : Form V)

noncomputable def initialRows (n : ℕ) :=
  (List.range n).map (linearRow B L)

noncomputable def previous (k : ℕ) :=
  (List.range k).map fun j => linearRow B L (j+1)

theorem split (k : ℕ) : initialRows B L (k+1) = L :: previous B L k := by
  unfold initialRows previous
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem quiet (n : ℕ) (x : V) :
    Quiet B L n x ↔ ∀ f ∈ initialRows B L n, f x = 0 := by
  simp only [initialRows, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, matches_row, Quiet]

theorem freely (n : ℕ) (least : ∀ j < n, ¬ Stops B L j) :
    Free (initialRows B L n) := by
  induction n with
  | zero =>
    intro t ht
    simp [initialRows] at ht
    exact ⟨0, by simp [values, initialRows, ht]⟩
  | succ n ih =>
    have existsZ : ∃ z, Quiet B L n z ∧ row B L n z ≠ 0 := by
      by_contra! no
      exact least n (by omega) no
    obtain ⟨z,hz,d⟩ := existsZ
    rw [← matches_row] at d
    have full := ih fun j hj => least j (by omega)
    have append : initialRows B L (n+1) = initialRows B L n ++ [linearRow B L n] := by
      simp [initialRows, List.range_succ]
    rw [append]
    intro t
    induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton t v _ =>
      intro ht
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_left_inj] at ht
      obtain ⟨x,hx⟩ := full t ht
      let b := (v - linearRow B L n x) / linearRow B L n z
      have agree : values (initialRows B L n) (x + b • z) = values (initialRows B L n) x := by
        apply List.map_congr_left
        intro f hf
        simp [map_add, map_smul, (quiet B L n z).mp hz f hf]
      have last : linearRow B L n (x + b • z) = v := by
        unfold b
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ d,
          add_sub_cancel]
      exact ⟨x+b • z, by
        unfold values at *
        rw [List.map_append, agree, hx, List.map_cons, last]
        rfl⟩

theorem scan_list (n : ℕ) (x : V) :
    scan B L n x = first (initialRows B L n) x 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [scan_succ, ih, split]
    have e : values (previous B L n) x = values (initialRows B L n) (B x) := by
      unfold values previous initialRows
      rw [List.map_map, List.map_map]
      rfl
    change choose (L x) _ = choose (L x) ((values (previous B L n) x).foldr choose 0)
    rw [e]
    rfl

theorem fallback (l : List (Form V)) (x : V) (a b : K)
    (h : (∀ f ∈ l, f x = 0) → a = b) : first l x a = first l x b := by
  induction l with
  | nil => exact h (by simp)
  | cons f l ih =>
    change choose (f x) (first l x a) = choose (f x) (first l x b)
    by_cases hz : f x = 0
    · rw [ih (fun t => h (by simp [hz]; exact t))]
    · simp [choose, hz]

theorem normalize [FiniteDimensional K V] (bij : Function.Bijective B) (k : ℕ)
    (stop : Stops B L (k+1)) (least : ∀ j < k+1, ¬ Stops B L j) :
    Free (L :: previous B L k) ∧ ∃ c : K, c ≠ 0 ∧
      ∀ x, scan B L (k+1) (B x) = first (previous B L k) x (c * L x) := by
  have full := freely B L (k+1) least
  rw [split] at full
  refine ⟨full, ?_⟩
  obtain ⟨p,hp⟩ := full (1 :: values (previous B L k) 0) (by simp [values])
  change L p :: values (previous B L k) p = _ at hp
  obtain ⟨lp,hp⟩ := List.cons.inj hp
  have zeros (g) (hg : g ∈ previous B L k) : g p = 0 := by
    have e : g p = g 0 := List.map_inj_left.mp hp g hg
    exact e.trans (map_zero g)
  let f := linearRow B L (k+1)
  have nz : f p ≠ 0 := by
    let : Finite V := Module.finite_of_finite K
    have active : ¬Quiet B L (k+1) (B p) := by
      apply reflect_closed B bij (fun z => ¬Quiet B L (k+1) z)
      · intro z no q
        apply no
        apply quiet_shift
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
        · exact q j lt
        · exact eq.symm ▸ stop z q
      · intro q
        exact one_ne_zero (lp.symm.trans (q 0 (Nat.zero_lt_succ _)))
    intro h
    apply active
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · rw [← row_succ, ← matches_row]
      exact zeros _ (List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩)
    · exact (matches_row B L _ p).symm.trans h
  refine ⟨f p,nz,fun x => ?_⟩
  have e : values (initialRows B L (k+1)) (B x) = values (previous B L k ++ [f]) x := by
    unfold values initialRows previous
    rw [List.range_succ, List.map_append, List.map_append, List.map_append,
      List.map_map, List.map_map, List.map_map]
    rfl
  rw [scan_list, first, e, values, List.map_append, List.foldr_append]
  change first (previous B L k) x (choose (f x) 0) = _
  apply fallback
  intro allZero
  have q : Quiet B L (k+1) (x - L x • p) := by
    rw [quiet, split]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simp [map_sub, map_smul, lp]
    · simp [map_sub, map_smul, allZero g hg, zeros g hg]
  have eq : f (x - L x • p) = 0 := (matches_row B L _ _).trans (stop _ q)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm] at eq
  exact (show choose (f x) 0 = f x by exact (show ∀ a : K, choose a 0 = a by decide) _).trans eq

end CfD.Reduction
