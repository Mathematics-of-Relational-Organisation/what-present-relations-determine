module

public import CfD.Reduction
public import CfD.Switching

/-! The minimum linear observation for the original held-form question (§5). -/

@[expose] public section

namespace CfD.ReturnReading
open CfD.History
open CfD.Minimum CfD.Switching CfD.Reduction
variable {V W I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The kernel conditions of Theorem 5.5. -/
def needs (A : V →ₗ[K] W) (L : Form V) (c : K) : List (Form V) → Prop
  | [] => True
  | [g] => ∀ z, A z = 0 → g z + c * L z = 0
  | g :: h :: l => ∀ z, A z = 0 → L z = 0 ∧ ∀ f ∈ g :: h :: l, f z = 0

theorem three_cases (A : V →ₗ[K] W) (L : Form V) (c : K) (hc : c ≠ 0)
    (l : List (Form V)) (free : Free (L :: l)) :
    sufficient A L c l ↔ needs A L c l := by
  match l with
  | [] =>
    refine ⟨fun _ => trivial, fun _ x y hx hy _ => ?_⟩
    exact (constant_answer L c x hx).trans (constant_answer L c y hy).symm
  | [g] => exact CfD.Minimum.singleton A L c g hc free
  | g :: h :: tail => exact multiple A L c g h tail free

/-- Combine 4.1, 5.3, 5.4 and 5.5 for a calibrated family passing the
ordered test. The coefficient is accompanied by its scan specification. -/
theorem minimum_for_held_forms [FiniteDimensional K V]
    (b : I → V ≃ₗ[K] V) (a : I) (L : Form V) (k : ℕ)
    (stop : Stops (b a) L (k+1)) (least : ∀ j < k+1, ¬ Stops (b a) L j)
    (ok : Test (fun i => b i) a L (k+1))
    (e : V → K) (cal : ∀ i x, L x = e x - e (b i x)) (A : V →ₗ[K] W) :
    ∃ c : K, c ≠ 0 ∧
      (∀ x, scan (b a) L (k+1) (b a x) =
        first (previous (b a).toLinearMap L k) x (c * L x)) ∧
      ((∃ d : W → Prop, ReadsForms (fun i => b i) e a (fun x => d (A x))) ↔
        needs A L c (previous (b a).toLinearMap L k)) := by
  let : Finite V := Module.finite_of_finite K
  obtain ⟨free,c,hc,hscan⟩ := CfD.Reduction.normalize (b a).toLinearMap L
    (b a).bijective k stop least
  refine ⟨c,hc,hscan,?_⟩
  have convertAnswer :
      (∃ d : W → Prop, ReadsForms (fun i => b i) e a (fun x => d (A x))) ↔
      (∃ d : W → Prop, ∀ x p, L x ≠ 0 → Prior (fun i => b i) L x p →
        (d (A x) ↔ p + L x = 0)) :=
    exists_congr fun d => reads_forms_iff (back := fun i => b i) (inc := L)
      (e := e) a cal (fun x => d (A x))
  refine convertAnswer.trans ((local_iff A a (b a).bijective stop ok).trans ?_)
  refine Iff.trans ?_ (three_cases A L c hc _ free)
  have eq (x : V) : scan (b a) L (k+1) (b a x) + L x = 0 ↔
      returns L c (previous (b a).toLinearMap L k) x := by
    change scan (b a).toLinearMap L (k+1) ((b a).toLinearMap x) + L x = 0 ↔ _
    rw [hscan, add_eq_zero_iff_eq_neg]
    rfl
  simp only [eq, sufficient]

end CfD.ReturnReading
