module

public import CfD.Network

/-! Conditional order selection within an explicit finite catalogue.
The conditions ask for responsiveness and sufficiency, without any return label. -/

@[expose] public section

namespace CfD.Selection
open CfD.Network CfD.History Edge

abbrev Index := Fin 8
abbrev Extra := Fin 3

/-- Entry 0 is the first order in the table. Entry 3 is the fourth. -/
def circuit : Index → List Edge
  | 0 => [ab, ba, ab, bc, cd, db, bd, da, ae, ea]
  | 1 => [ab, ba, ab, bd, db, bc, cd, da, ae, ea]
  | 2 => [ab, bc, cd, da, ab, bd, db, ba, ae, ea]
  | 3 => [ab, bc, cd, db, ba, ab, bd, da, ae, ea]
  | 4 => [ab, bc, cd, db, bd, da, ab, ba, ae, ea]
  | 5 => [ab, bd, da, ab, bc, cd, db, ba, ae, ea]
  | 6 => [ab, bd, db, ba, ab, bc, cd, da, ae, ea]
  | 7 => [ab, bd, db, bc, cd, da, ab, ba, ae, ea]

def go (i : Index) (x : X) := run x (circuit i)
def act (x : X) (is : List Index) := is.foldl (fun z i => go i z) x

theorem act_cons (i : Index) (is : List Index) (x : X) :
    act x (i::is) = act (go i x) is := rfl

def extra (k : Extra) (x : X) : K :=
  match k with
  | 0 => x.2.2.1
  | 1 => x.2.2.2.1
  | 2 => x.2.2.2.2

def Varies (M : Index → Prop) : Prop :=
  ∃ is : List Index, (∀ i ∈ is, M i) ∧ ∃ x y : X,
    inc x ≠ 0 ∧ x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ (act x is).1 ≠ (act y is).1

def Enough (M : Index → Prop) (k : Extra) : Prop :=
  ∀ is : List Index, (∀ i ∈ is, M i) → ∀ x y : X,
    inc x ≠ 0 → x.1 = y.1 → x.2.1 = y.2.1 → extra k x = extra k y →
      (act x is).1 = (act y is).1

theorem counts (i : Index) (e : Edge) :
    (circuit i).count e = [ea, ae, ab, ab, ba, bc, bd, cd, da, db].count e := by
  revert i
  cases e <;> decide

def probe (i : Index) (k : Extra) : X :=
  if i = 3 ∨ (i = 6 ∧ k = 1) then (0, 1, 1, 0, 0)
  else if k = 2 ∨ i = 6 then (0, 1, 0, 1, 0)
  else (0, 1, 0, 0, 1)

set_option maxHeartbeats 3000000 in
theorem witnesses : ∀ i : Index, ∀ k : Extra, i ≠ 2 → ¬(i = 3 ∧ k = 0) →
    let y := probe i k
    extra k origin = extra k y ∧
    ((act origin [i]).1 ≠ (act y [i]).1 ∨ (act origin [i, i]).1 ≠ (act y [i, i]).1) := by
  decide

set_option maxHeartbeats 5000000 in
theorem reduced : ∀ u v w c d : K,
    let x : X := (u, v, w, c, d)
    ((go 2 x).1 = -u - v ∧ (go 2 x).2.1 = u) ∧
    triple (go 3 x) = turn (triple x) := by decide

theorem only_third (is : List Index) (all : ∀ i ∈ is, i = 2) (x y : X)
    (u : x.1 = y.1) (v : x.2.1 = y.2.1) : (act x is).1 = (act y is).1 := by
  induction is generalizing x y with
  | nil => exact u
  | cons i is ih =>
    obtain ⟨a, b, c, d, e⟩ := x
    obtain ⟨f, g, h, j, k⟩ := y
    have ii := all i List.mem_cons_self
    subst i
    rw [act_cons, act_cons]
    refine ih (fun t m => all _ (List.mem_cons_of_mem _ m))
      (go 2 (a, b, c, d, e)) (go 2 (f, g, h, j, k)) ?_ ?_
    · rw [(reduced a b c d e).1.1, (reduced f g h j k).1.1]
      exact congrArg₂ (fun p q : K => -p - q) u v
    · rw [(reduced a b c d e).1.2, (reduced f g h j k).1.2]
      exact u

theorem only_fourth (is : List Index) (all : ∀ i ∈ is, i = 3) (x y : X)
    (u : triple x = triple y) : triple (act x is) = triple (act y is) := by
  induction is generalizing x y with
  | nil => exact u
  | cons i is ih =>
    have eq (z : X) : triple (go 3 z) = turn (triple z) := by
      obtain ⟨a, b, c, d, e⟩ := z
      exact (reduced a b c d e).2
    have ii := all i List.mem_cons_self
    subst i
    rw [act_cons, act_cons]
    refine ih (fun t m => all _ (List.mem_cons_of_mem _ m)) (go 3 x) (go 3 y) ?_
    rw [eq, eq, u]

theorem selected (M : Index → Prop) (k : Extra) :
    Varies M ∧ Enough M k ↔ (∀ i, M i ↔ i = 3) ∧ k = 0 := by
  constructor
  · rintro ⟨⟨is, legal, x, y, _, u, v, ne⟩, ok⟩
    have classify (i : Index) (hi : M i) : i = 2 ∨ (i = 3 ∧ k = 0) := by
      by_contra! bad
      obtain ⟨h, dif⟩ := witnesses i k bad.1 (fun p => bad.2 p.1 p.2)
      have p : (probe i k).1 = 0 ∧ (probe i k).2.1 = 1 := by
        unfold probe
        split <;> first | exact ⟨rfl, rfl⟩ | split <;> exact ⟨rfl, rfl⟩
      rcases dif with d | d
      · exact d (ok [i] (by simpa) origin _ (by decide) p.1.symm p.2.symm h)
      · exact d (ok [i, i] (by simpa) origin _ (by decide) p.1.symm p.2.symm h)
    have exists4 : M 3 ∧ k = 0 := by
      by_contra bad
      apply ne
      apply only_third is _ x y u v
      intro i h
      rcases classify _ (legal i h) with e | ⟨e, q⟩
      · exact e
      · exact (bad ⟨e ▸ legal i h, q⟩).elim
    obtain ⟨h4, rfl⟩ := exists4
    have nm : ¬ M 2 := by
      intro h
      have e := ok [2, 3] (by simp [h, h4]) origin (0, 1, 0, 0, 1) (by decide) rfl rfl rfl
      exact (by decide : (act origin [2, 3]).1 ≠ (act (0, 1, 0, 0, 1) [2, 3]).1) e
    exact ⟨fun i => ⟨fun h => ((classify i h).resolve_left (fun e => nm (e ▸ h))).1,
      fun e => e.symm ▸ h4⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    constructor
    · exact ⟨[3], by simp [h], origin, (0, 1, 1, 0, 0), by decide, rfl, rfl, by decide⟩
    · intro is yes x y _ u v w
      have same : triple x = triple y := Prod.ext u (Prod.ext v w)
      exact congrArg (fun t : K × K × K => t.1) (only_fourth is (fun i hi => (h i).mp (yes i hi)) x y same)

end CfD.Selection
