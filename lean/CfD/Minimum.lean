module

public import CfD.Dimension

/-! Exactly what a linear observation must retain to decide return
on the full live domain. The observation may be processed arbitrarily. -/

@[expose] public section

namespace CfD.Minimum
open CfD.History

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
abbrev Form (V : Type*) [AddCommGroup V] [Module K V] := V →ₗ[K] K

def values (l : List (Form V)) (x : V) := l.map fun g => g x
def Free (l : List (Form V)) :=
  ∀ t : List K, t.length = l.length → ∃ x, values l x = t

def choose (a b : K) := if a = 0 then b else a
def first (l : List (Form V)) (x : V) (last : K) := (values l x).foldr choose last

variable (A : V →ₗ[K] W) (L : Form V) (c : K)

def returns (l : List (Form V)) (x : V) :=
  first l x (c * L x) = -L x

def sufficient (l : List (Form V)) :=
  ∀ x y, L x ≠ 0 → L y ≠ 0 → A x = A y → (returns L c l x ↔ returns L c l y)

theorem constant_answer (x : V) (live : L x ≠ 0) :
    returns L c [] x ↔ c = -1 := by
  exact (show ∀ a t : K, t ≠ 0 → (a*t = -t ↔ a = -1) by decide) _ _ live

theorem singleton (g : Form V) (hc : c ≠ 0) (free : Free [L,g]) :
    sufficient A L c [g] ↔ ∀ z, A z = 0 → g z + c * L z = 0 := by
  have test : ∀ a t r : K, a ≠ 0 → t ≠ 0 →
      (choose r (a*t) = -t ↔ ((r+a*t=0) ↔ a=1)) := by decide
  have answer (x : V) (h : L x ≠ 0) :
      returns L c [g] x ↔ ((g x + c * L x = 0) ↔ c = 1) := test c _ _ hc h
  constructor
  · intro ok z hz
    have can : ∀ b : K, ∃ t : K, t ≠ 0 ∧ t+b ≠ 0 := by decide
    obtain ⟨t,ht,ht'⟩ := can (L z)
    obtain ⟨x,hx⟩ := free [t,-(c*t)] rfl
    simp only [values, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
    have lx : L x ≠ 0 := hx.1.symm ▸ ht
    have ly : L (x+z) ≠ 0 := by rw [map_add, hx.1]; exact ht'
    have same := ok x (x+z) lx ly (by rw [map_add, hz, add_zero])
    rw [answer _ lx, answer _ ly, map_add, map_add, hx.1, hx.2, mul_add,
      neg_add_cancel, add_add_add_comm, neg_add_cancel, zero_add] at same
    tauto
  · intro h x y hx hy eq
    have d := h (x-y) (by rw [map_sub, eq, sub_self])
    rw [map_sub, map_sub, mul_sub, sub_add_sub_comm, sub_eq_zero] at d
    rw [answer _ hx, answer _ hy, d]

/- Opposite live signs cannot be obscured by shifting two or more free rows. -/
set_option maxHeartbeats 1000000 in
theorem separate : ∀ t a b : K, t ≠ 0 → ∃ p q : K, ∀ r s : K,
    ¬ (choose p (choose q r) = -t ↔ choose (p+a) (choose (q+b) s) = -(t+t)) := by
  decide

theorem doubles (l : List (Form V)) (x z : V) (r s : K)
    (matchRows : values l x = values l z)
    (same : first l x r = -1 ↔ first l (x+z) s = -1) :
    ∀ g ∈ l, g z = 0 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    change g x :: values l x = g z :: values l z at matchRows
    obtain ⟨p,q⟩ := List.cons.inj matchRows
    change choose (g x) (first l x r) = -1 ↔ choose (g (x+z)) (first l (x+z) s) = -1 at same
    rw [p, map_add, p] at same
    have force : ∀ a u v : K, (choose a u = -1 ↔ choose (a+a) v = -1) → a=0 := by decide
    have eq := force _ _ _ same
    rw [eq, add_zero] at same
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hl
    · exact eq
    · exact ih q same _ hl

theorem multiple (g h : Form V) (l : List (Form V)) (free : Free (L::g::h::l)) :
    sufficient A L c (g::h::l) ↔
    ∀ z, A z = 0 → L z = 0 ∧ ∀ f ∈ g::h::l, f z = 0 := by
  constructor
  · intro ok z hz
    have seen (x : V) : A x = A (x+z) := by rw [map_add, hz, add_zero]
    have fixed : L z = 0 := by
      by_contra live
      obtain ⟨p,q,diff⟩ := separate (L z) (g z) (h z) live
      obtain ⟨x,hx⟩ := free (L z::p::q::values l z) (by simp [values])
      change L x::g x::h x::values l x = L z::p::q::values l z at hx
      simp only [List.cons.injEq] at hx
      have ly : L (x+z) ≠ 0 := by
        rw [map_add, hx.1]
        exact (show ∀ t : K, t ≠ 0 → t+t ≠ 0 by decide) _ live
      have same := ok x (x+z) (hx.1.symm ▸ live) ly (seen x)
      simp only [returns, first, values, List.map_cons, List.foldr_cons,
        map_add, hx.1, hx.2.1, hx.2.2.1] at same
      exact diff _ _ same
    refine ⟨fixed, ?_⟩
    obtain ⟨x,hx⟩ := free (1::values (g::h::l) z) (by simp [values])
    obtain ⟨lx,matchRows⟩ := List.cons.inj hx
    change L x = 1 at lx
    have ly : L (x+z) = 1 := by rw [map_add, lx, fixed, add_zero]
    have same := ok x (x+z) (by rw [lx]; exact one_ne_zero)
      (by rw [ly]; exact one_ne_zero) (seen x)
    unfold returns at same
    rw [lx, ly] at same
    exact doubles _ _ _ _ _ matchRows same
  · intro need x y _ _ eq
    obtain ⟨hL,hs⟩ := need (x-y) (by rw [map_sub, eq, sub_self])
    rw [map_sub, sub_eq_zero] at hL
    have he : values (g::h::l) x = values (g::h::l) y := by
      apply List.map_congr_left
      intro f hf
      exact sub_eq_zero.mp ((map_sub f x y).symm.trans (hs f hf))
    unfold returns first
    rw [he, hL]

end CfD.Minimum
