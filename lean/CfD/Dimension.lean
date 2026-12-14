module

public import CfD.Switching
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

/-! Finitely many ordered rows suffice. No bound on the history is assumed. -/

@[expose] public section

namespace CfD.Dimension
open CfD.History CfD.Switching
open Module

variable {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V) (L : V →ₗ[K] K)

noncomputable def linearRow : ℕ → V →ₗ[K] K :=
  Nat.rec (motive := fun _ => V →ₗ[K] K) L (fun _ f => f.comp B)

theorem matches_row (n : ℕ) (x : V) : linearRow B L n x = row B L n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (B x)

noncomputable def quietSpace (n : ℕ) : Submodule K V :=
  ⨅ k : Fin n, LinearMap.ker (linearRow B L k)

theorem quiet_mem (x : V) (n : ℕ) : x ∈ quietSpace B L n ↔ Quiet B L n x := by
  simp only [quietSpace, Submodule.mem_iInf, LinearMap.mem_ker, matches_row]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h _ k.isLt⟩

theorem bound [FiniteDimensional K V] : ∃ r ≤ finrank K V, Stops B L r := by
  by_contra no
  have strict (n : ℕ) (hn : n ≤ finrank K V) :
      quietSpace B L (n + 1) < quietSpace B L n := by
    constructor
    · intro x hx
      exact (quiet_mem B L x n).mpr fun k hk =>
        (quiet_mem B L x (n + 1)).mp hx k (Nat.lt_succ_of_lt hk)
    · intro rev
      apply no
      refine ⟨n, hn, fun x h => ?_⟩
      exact (quiet_mem B L x (n + 1)).mp (rev ((quiet_mem B L x n).mpr h)) n
        (Nat.lt_succ_self n)
  have decreases (n : ℕ) (hn : n ≤ finrank K V + 1) :
      finrank K (quietSpace B L n) + n ≤ finrank K V := by
    induction n with
    | zero => exact Submodule.finrank_le _
    | succ n ih =>
      have prev := ih (by omega)
      have step := Submodule.finrank_lt_finrank_of_lt (strict n (by omega))
      omega
  have bad := decreases _ le_rfl
  omega

/-- The finite-dimensional statement in the paper. The increment, all
permitted predecessor maps and the reference index are explicit arguments. -/
theorem ordered_criterion [FiniteDimensional K V] {I : Type*}
    (b : I → V ≃ₗ[K] V) (a : I) :
    ∃ r ≤ finrank K V, Stops (b a) L r ∧
      (Recovers (fun i => b i) L ↔ Test (fun i => b i) a L r) ∧
      (Test (fun i => b i) a L r →
        Consistent (fun i => b i) L (fun x => scan (b a) L r (b a x))) := by
  let : Finite V := Module.finite_of_finite K
  obtain ⟨r, le, stop⟩ := bound (b a).toLinearMap L
  refine ⟨r, le, stop, ?_, scan_consistent stop⟩
  exact switching_iff a (fun i => (b i).bijective) (fun i => map_add (b i))
    (map_add L) stop

end CfD.Dimension
