module

public import CfD.Separation
public import CfD.Horizons
public import CfD.ReturnReading

/-! The cost of a return test for A/B and F/G, and the first disagreement
between two A/C continuations (§8). -/

@[expose] public section

namespace CfD.ReadingCosts
open CfD.Network CfD.Network.Route CfD.History

theorem ac_start : ∀ i j : Bool,
    let y := next (pair A C i) origin
    y.1 = 0 ∧ (next (pair A C j) y).1 = 2 := by decide

theorem ac_third :
    (next A (next A (next A origin))).1 = 1 ∧
    (next A (next C (next C origin))).1 = 2 := by decide

def a1 (x : X) := x.2.1 - x.2.2.1
def g1 (x : X) := x.2.1 - x.2.2.2.2
def g2 (x : X) := let (u,v,w,_,d) := x; -u-v+w+d
def g3 (x : X) := let (u,v,_,c,d) := x; -u+v-c+d
def g4 (x : X) := let (u,v,w,c,d) := x; -u+v+w+c+d

set_option maxHeartbeats 10000000 in
theorem ab : ∀ u v w c d : K, let x : X := (u,v,w,c,d)
    inc (back A x) = a1 x ∧ a1 (back A x) = inc x - a1 x ∧
    inc (back B x) = a1 x ∧ a1 (back B x) = inc x - a1 x ∧
    a1 x + inc x = x.1 - x.2.2.1 := by decide

set_option maxHeartbeats 22000000 in
theorem fg : ∀ u v w c d : K, let x : X := (u,v,w,c,d)
    inc (back F x) = g1 x ∧ g1 (back F x) = g2 x ∧
    g2 (back F x) = g3 x ∧ g3 (back F x) = g4 x ∧
    inc (back G x) = g1 x ∧ g1 (back G x) = g2 x ∧
    g2 (back G x) = g3 x + g2 x ∧ g3 (back G x) = g4 x + g2 x ∧
    g4 x = -inc x - g1 x + g2 x - g3 x := by decide

set_option maxHeartbeats 3000000 in
theorem kernel : ∀ u v w c d : K, let x : X := (u,v,w,c,d)
    (inc x = 0 ∧ g1 x = 0 ∧ g2 x = 0 ∧ g3 x = 0) ↔
    (u = v ∧ u = w ∧ u = c ∧ u = d) := by decide

theorem guard_matters :
    inc origin ≠ 0 ∧ inc (back F origin) = 1 ∧ inc (back G origin) = 1 ∧
    g2 (back F origin) = 1 ∧ g2 (back G origin) = 0 := by decide

open CfD.Minimum

/- The coordinate projections let us use the general minimum theorem on
the same five-tuples on which the contact words act. -/
def uRow : Form X := LinearMap.fst K _ _
def tail4 : X →ₗ[K] K × K × K × K := LinearMap.snd K _ _
def vRow : Form X := (LinearMap.fst K _ _).comp tail4
def tail3 : X →ₗ[K] K × K × K := (LinearMap.snd K _ _).comp tail4
def wRow : Form X := (LinearMap.fst K _ _).comp tail3
def tail2 : X →ₗ[K] K × K := (LinearMap.snd K _ _).comp tail3
def cRow : Form X := (LinearMap.fst K _ _).comp tail2
def dRow : Form X := (LinearMap.snd K _ _).comp tail2

def liveRow := uRow - vRow
def abRow := vRow - wRow
def firstFG := vRow - dRow
def secondFG := -uRow - vRow + wRow + dRow
def thirdFG := -uRow + vRow - cRow + dRow

def one : Form X := abRow + liveRow
def four := liveRow.prod (firstFG.prod (secondFG.prod thirdFG))

/-- Prescribe the four successive independent values, setting d to zero. -/
def realise (l p q r : K) : X := (l+p, p, q+(l+p)+p, -l-r, 0)

theorem right_inverse : ∀ l p q r : K, four (realise l p q r) = (l,p,q,r) := by
  decide

theorem free_ab : Free [liveRow, abRow] := by
  rintro (_ | ⟨l, _ | ⟨p, _ | ⟨_,_⟩⟩⟩) h <;> simp at h
  exact ⟨(l,0,-p,0,0), (by
    change [l - 0, 0 - -p] = [l,p]
    simp)⟩

theorem free_fg : Free [liveRow, firstFG, secondFG, thirdFG] := by
  rintro (_ | ⟨l, _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨_,_⟩⟩⟩⟩⟩) h <;> simp at h
  exact ⟨realise l p q r, congrArg (fun z : K × K × K × K =>
    [z.1,z.2.1,z.2.2.1,z.2.2.2]) (right_inverse l p q r)⟩

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- A single decoder must work for every live input and every compatible past. -/
def Reads (m n : Route) (obs : X →ₗ[K] W) :=
  ∃ d : W → Prop, ReadsForms (priorMap m n) Prod.fst false (fun x => d (obs x))

theorem reads_iff (m n : Route) (hold : X → K)
    (cert : Consistent (priorMap m n) inc hold) (obs : X →ₗ[K] W)
    (c : K) (rows : List (Form X))
    (test : ∀ x, inc x ≠ 0 → (returns liveRow c rows x ↔ hold x + inc x = 0)) :
    Reads m n obs ↔ sufficient obs liveRow c rows := by
  have calib : ∀ i x, inc x = x.1 - (priorMap m n i x).1 :=
    fun i => cal (pair m n i)
  have bij : Function.Bijective (priorMap m n false) :=
    ⟨Function.LeftInverse.injective (g := next m) (fun x => (inverse m x).2),
     Function.RightInverse.surjective (g := next m) (fun x => (inverse m x).1)⟩
  constructor
  · rintro ⟨d, hd⟩
    have read := (reads_forms_iff (e := Prod.fst) false calib _).mp hd
    have value (x : X) (hx : inc x ≠ 0) : d (obs x) ↔ returns liveRow c rows x := by
      have live : x.1 ≠ (priorMap m n false x).1 := sub_ne_zero.mp (calib false x ▸ hx)
      obtain ⟨_, hp⟩ := Horizons.before_exists (e := Prod.fst) false bij x live
      have prior := from_forms (e := Prod.fst) calib hp
      rw [test x hx, certified cert prior]
      exact read x _ hx prior
    intro x y hx hy eq
    rw [← value x hx, ← value y hy, eq]
  · intro h
    refine ⟨fun z => ∃ x, inc x ≠ 0 ∧ obs x = z ∧ returns liveRow c rows x, ?_⟩
    apply (reads_forms_iff (e := Prod.fst) false calib _).mpr
    intro x p hx hp
    rw [← certified cert hp, ← test x hx]
    exact ⟨fun ⟨y, hy, eq, ret⟩ => (h y x hy hx eq).mp ret, fun ret => ⟨x,hx,rfl,ret⟩⟩

theorem ab_test (x : X) (_ : inc x ≠ 0) :
    returns liveRow 1 [abRow] x ↔ holdAB x + inc x = 0 := by
  change choose (x.2.1 - x.2.2.1) (1 * inc x) = -inc x ↔ _
  rw [one_mul, ← add_eq_zero_iff_eq_neg]
  simp only [choose, holdAB, inc, sub_eq_zero]

theorem fg_test (x : X) (_ : inc x ≠ 0) :
    returns liveRow (-1) [firstFG,secondFG,thirdFG] x ↔ holdFG x + inc x = 0 := by
  obtain ⟨u,v,w,c,d⟩ := x
  let x : X := (u,v,w,c,d)
  change choose (g1 x) (choose (g2 x) (choose (g3 x) (-1 * inc x))) = -inc x ↔
    (if g1 x ≠ 0 then g1 x else if g2 x ≠ 0 then g2 x else
      if g3 x ≠ 0 then g3 x else g4 x) + inc x = 0
  have last := (fg u v w c d).2.2.2.2.2.2.2.2
  rw [← add_eq_zero_iff_eq_neg, neg_one_mul]
  by_cases h₁ : g1 x = 0 <;> simp [choose,h₁]
  by_cases h₂ : g2 x = 0 <;> simp [h₂]
  by_cases h₃ : g3 x = 0 <;> simp [h₃]
  change g4 x = -inc x - g1 x + g2 x - g3 x at last
  simp [last,h₁,h₂,h₃]

theorem ab_iff (obs : X →ₗ[K] W) : Reads A B obs ↔ obs.ker ≤ one.ker := by
  rw [reads_iff A B _ certificates.1 obs 1 _ ab_test,
    CfD.Minimum.singleton obs liveRow 1 abRow one_ne_zero free_ab]
  simp only [one_mul]
  rfl

theorem fg_iff (obs : X →ₗ[K] W) : Reads F G obs ↔ obs.ker ≤ four.ker := by
  rw [reads_iff F G _ certificates.2 obs (-1) _ fg_test,
    multiple obs liveRow (-1) firstFG secondFG [thirdFG] free_fg]
  change _ ↔ ∀ z, obs z = 0 →
    (liveRow z, firstFG z, secondFG z, thirdFG z) = (0 : K × K × K × K)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk_eq_zero]
  simp

theorem rank_bound {Y : Type*} [AddCommGroup Y] [Module K Y]
    (obs : X →ₗ[K] W) (required : X →ₗ[K] Y) (h : obs.ker ≤ required.ker) :
    Module.finrank K required.range ≤ Module.finrank K obs.range := by
  have := Submodule.finrank_mono h
  have a := obs.finrank_range_add_finrank_ker
  have b := required.finrank_range_add_finrank_ker
  omega

theorem rank_one : Module.finrank K one.range = 1 := by
  have onto : Function.Surjective one := by
    intro l
    refine ⟨(l,0,0,0,0), ?_⟩
    change (0 - 0) + (l - 0) = l
    simp
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self]

theorem rank_four : Module.finrank K four.range = 4 := by
  have onto : Function.Surjective four := by
    rintro ⟨l,p,q,r⟩
    exact ⟨_, right_inverse l p q r⟩
  rw [LinearMap.range_eq_top.mpr onto, finrank_top]
  simp only [Module.finrank_prod, Module.finrank_self]

theorem minimum_ab (obs : X →ₗ[K] W) :
    Reads A B one ∧ Module.finrank K one.range = 1 ∧
    (Reads A B obs → 1 ≤ Module.finrank K obs.range) := by
  refine ⟨(ab_iff one).mpr le_rfl, rank_one, fun h => ?_⟩
  rw [← rank_one]
  exact rank_bound obs one ((ab_iff obs).mp h)

theorem minimum_fg (obs : X →ₗ[K] W) :
    Reads F G four ∧ Module.finrank K four.range = 4 ∧
    (Reads F G obs → 4 ≤ Module.finrank K obs.range) := by
  refine ⟨(fg_iff four).mpr le_rfl, rank_four, fun h => ?_⟩
  rw [← rank_four]
  exact rank_bound obs four ((fg_iff obs).mp h)

end CfD.ReadingCosts
