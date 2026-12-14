module

public import CfD.Network

/-! For the same present and contact counts, the four permitted pairs
realise all combinations of recall and agreement on the next attempt. -/

@[expose] public section

namespace CfD.Network
open CfD.History Route

def pair (m n : Route) (i : Bool) := if i then n else m
def priorMap (m n : Route) (i : Bool) := back (pair m n i)
def commonNext (m n : Route) (x : X) : Prop := (next m x).1 = (next n x).1

def certain (m n : Route) (x : X) : Prop :=
  ∀ p q, Prior (priorMap m n) inc x p → Prior (priorMap m n) inc x q →
    (p + inc x = 0 ↔ q + inc x = 0)

def holdAB (x : X) : K :=
  let (u, v, w, _, _) := x
  if v = w then u - v else v - w

def holdFG (x : X) : K :=
  let (u, v, w, c, d) := x
  if v - d ≠ 0 then v - d
  else if -u - v + w + d ≠ 0 then -u - v + w + d
  else if -u + v - c + d ≠ 0 then -u + v - c + d
  else -u + v + w + c + d

set_option maxHeartbeats 12000000 in
theorem certificates :
    Consistent (priorMap A B) inc holdAB ∧ Consistent (priorMap F G) inc holdFG := by
  constructor <;> intro i x <;> obtain ⟨u, v, w, c, d⟩ := x <;>
    revert u v w c d <;> cases i <;> decide

theorem recoverable : Recovers (priorMap A B) inc ∧ Recovers (priorMap F G) inc :=
  ⟨recovers_of_consistent certificates.1, recovers_of_consistent certificates.2⟩

theorem origin_returns :
    Prior (priorMap A B) inc origin 1 ∧ Prior (priorMap F G) inc origin 1 ∧
    (∀ p, Prior (priorMap A B) inc origin p → p + inc origin = 0) ∧
    (∀ p, Prior (priorMap F G) inc origin p → p + inc origin = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Prior.hit (back := priorMap A B) (inc := inc) false origin (by decide)
  · exact Prior.hit (back := priorMap F G) (inc := inc) false origin (by decide)
  · intro p hp
    rw [← certified certificates.1 hp]
    decide
  · intro p hp
    rw [← certified certificates.2 hp]
    decide

theorem conflicting_AC :
    Prior (priorMap A C) inc origin 1 ∧ Prior (priorMap A C) inc origin 2 := by
  constructor
  · exact Prior.hit (back := priorMap A C) (inc := inc) false origin (by decide)
  · apply Prior.skip true origin (by decide)
    exact Prior.hit (back := priorMap A C) (inc := inc) true
      (priorMap A C true origin) (by decide)

theorem conflicting_GD :
    Prior (priorMap G D) inc origin 1 ∧ Prior (priorMap G D) inc origin 2 := by
  constructor
  · exact Prior.hit (back := priorMap G D) (inc := inc) false origin (by decide)
  · exact Prior.hit (back := priorMap G D) (inc := inc) true origin (by decide)

theorem four_cases :
    (certain A B origin ∧ commonNext A B origin) ∧
    (certain F G origin ∧ ¬commonNext F G origin) ∧
    (¬certain A C origin ∧ commonNext A C origin) ∧
    (¬certain G D origin ∧ ¬commonNext G D origin) := by
  obtain ⟨_, _, ab, fg⟩ := origin_returns
  refine ⟨⟨fun p q a b => iff_of_true (ab p a) (ab q b), ?_⟩,
    ⟨fun p q a b => iff_of_true (fg p a) (fg q b), ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold commonNext; decide
  · unfold commonNext; decide
  · exact fun h => (by decide : (2:K) + inc origin ≠ 0)
      ((h 1 2 conflicting_AC.1 conflicting_AC.2).mp (by decide))
  · unfold commonNext; decide
  · exact fun h => (by decide : (2:K) + inc origin ≠ 0)
      ((h 1 2 conflicting_GD.1 conflicting_GD.2).mp (by decide))
  · unfold commonNext; decide

def iterateAB (is : List Bool) (x : X) : X :=
  is.foldl (fun z i => next (pair A B i) z) x

theorem iterate_cons (i : Bool) (is : List Bool) (x : X) :
    iterateAB (i::is) x = iterateAB is (next (pair A B i) x) := rfl

theorem all_AB (is : List Bool) (x : X) :
    triple (iterateAB is x) = turn^[is.length] (triple x) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [iterate_cons, ih, List.length_cons, Function.iterate_succ_apply]
    obtain ⟨u, v, w, c, d⟩ := x
    obtain ⟨a, b, _⟩ := first_three u v w c d
    cases i
    · exact congrArg (turn^[is.length]) a
    · exact congrArg (turn^[is.length]) b

theorem all_AC (x : X) : commonNext A C x := by
  obtain ⟨u, v, w, c, d⟩ := x
  obtain ⟨a, _, c⟩ := first_three u v w c d
  exact (congrArg Prod.fst a).trans (congrArg Prod.fst c).symm

end CfD.Network
