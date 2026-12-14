module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate

/-! The receiver has just replied. Its role, partner and an additional
participant hold u,v,w. All six two-output rules are included. -/
@[expose] public section

namespace CfD.ThreeResponses
abbrev F := ZMod 3
abbrev X := F × F × F
set_option genCtorIdx false in
inductive Rule
  | vw | vz | wv | wz | zv | zw
open Rule

def index : Rule → Nat
  | vw => 0
  | vz => 1
  | wv => 2
  | wz => 3
  | zv => 4
  | zw => 5

theorem index_injective : Function.Injective index := by
  intro a b
  cases a <;> cases b <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)

instance : DecidableEq Rule := fun a b =>
  if h : index a = index b then isTrue (index_injective h)
  else isFalse (fun e => h (congrArg index e))

def pair (m : Rule) (v w : F) : F × F :=
  match m with
  | vw => (v,w)
  | vz => (v,-v-w)
  | wv => (w,v)
  | wz => (w,-v-w)
  | zv => (-v-w,v)
  | zw => (-v-w,w)

def one (m : Rule) (x : X) : X :=
  let p := pair m x.2.1 x.2.2
  (-x.1-p.1,x.1,p.2)

def live (x : X) := x.1 != x.2.1
def event (m : Rule) (x : X) : X :=
  let y := one m x
  if live y then y else one m y

def pattern (x : X) := (x.2.2==x.2.1,x.2.2==x.1)
def bit (m : Rule) (x : X) := (event m x).1 == x.2.1
def two (m : Rule) (x : X) := (bit m x,bit m (event m x))
def answer (m : Rule) (x : X) :=
  match m with
  | vw | vz => false
  | wv => x.2.2==x.1
  | zw => x.2.2==x.2.1
  | wz | zv => (x.2.2==x.1) || (x.2.2==x.2.1)

set_option maxHeartbeats 1200000 in
theorem no_second_silence : ∀ m : Rule, ∀ x : X, live x →
    live (event m x) ∧ (event m x).2.1=x.1 := by
  intro m
  cases m <;> decide

set_option maxHeartbeats 1200000 in
theorem actual_answer : ∀ m : Rule, ∀ x : X, live x →
    answer m (event m x)=bit m x := by
  intro m
  cases m <;> decide

/-- There are only three normalized live configurations. -/
def rep (t : F) : X := (0,1,t)

theorem silent_equivalence : ∀ x : X, live x →
    event wz x = event zv x := by decide

def frame (x : X) : X := (x.1,x.2.1,x.2.2+x.2.1-x.1)
def unframe (x : X) : X := (x.1,x.2.1,x.2.2-x.2.1+x.1)
theorem iso : ∀ x : X, frame (unframe x)=x ∧ unframe (frame x)=x := by decide

theorem conjugate : ∀ x : X, live x →
    frame (event wv x)=event zw (frame x) ∧
    answer wv x=answer zw (frame x) := by decide

theorem same_future (n : Nat) (x : X) (h : live x) :
    frame ((event wv)^[n] x)=(event zw)^[n] (frame x) ∧ live ((event wv)^[n] x) := by
  induction n with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(conjugate _ ih.2).1.trans (congrArg (event zw) ih.1),
      (no_second_silence wv _ ih.2).1⟩

theorem distinguish : ∀ m : Rule, m ≠ vw → m ≠ vz →
    ∀ a b : F, two m (rep a)=two m (rep b) → a=b := by
  intro m
  cases m <;> decide

theorem constant_report : ∀ x : X, live x → bit vw x=false ∧ bit vz x=false := by decide

/-- A test of relational change at the receiving scale. -/
def changes (m : Rule) : Prop :=
  ∀ x : X, live x → pattern (event m x) ≠ pattern x

def moves (m : Rule) : Prop :=
  ∃ x : X, live x ∧ (event m x).2.2 ≠ x.2.2

set_option maxHeartbeats 1200000 in
theorem turnover : ∀ m : Rule, changes m ↔ m=vw ∨ m=wv ∨ m=zw := by
  unfold changes
  intro m
  cases m <;> decide

set_option maxHeartbeats 1200000 in
theorem participation : ∀ m : Rule, moves m ↔ m=vz ∨ m=wv ∨ m=wz ∨ m=zv := by
  unfold moves
  intro m
  cases m <;> decide

theorem only_exchange (m : Rule) : changes m ∧ moves m ↔ m=wv := by
  rw [turnover,participation]
  cases m <;> decide

theorem moves_soon : ∀ x : X, live x → (event wv x).2.2 ≠ x.2.2 ∨
    (event wv (event wv x)).2.2 ≠ (event wv x).2.2 ∨
    (event wv (event wv (event wv x))).2.2 ≠ (event wv (event wv x)).2.2 := by decide

theorem sharp_three : let x := rep 0
    (event wv x).2.2 = x.2.2 ∧ (event wv (event wv x)).2.2 = x.2.2 := by decide

theorem switching : one wz (1,2,1)=(1,1,0) ∧ one zv (1,0,2)=(1,1,0) ∧
    one zv (1,1,0)=(0,1,1) ∧ one wz (1,1,0)=(2,1,2) := by decide

/-- A single nonzero affine response cannot pick out a single form. -/
theorem positive_other : ∀ a b r : F, a+b*r ≠ 0 →
    ∃ t : F, t ≠ r ∧ a+b*t ≠ 0 := by decide

def change (m : Rule) (x : X) := live (one m x)

theorem exchange_signals : ∀ x : X, live x →
    change wv x = (!answer wv x) ∧
    (change wv (one wv x) && change wv (one wv (one wv x))) = answer wv x := by decide

theorem fixed_signals : ∀ x : X, live x →
    change zw (one zw x) = (!answer zw x) ∧
    (change zw x && change zw (one zw (one zw x))) = answer zw x := by decide

theorem positive_first : ∀ x : X, live x → change zv x = answer zv x := by decide

/-- Five further actual changes. The unknown rule stays fixed. -/
def future (m : Rule) (x : X) : F × F × F × F × F × F :=
  let a := event m x
  let b := event m a
  let c := event m b
  let d := event m c
  let e := event m d
  (x.1,a.1,b.1,c.1,d.1,e.1)

def decode (s : F × F × F × F × F × F) : Bool :=
  let (a,_,b,_,d,e) := s
  (d == a) && ((b == a) || (b == e))

set_option maxHeartbeats 6000000 in
theorem recover_five : ∀ m : Rule, ∀ x : X, live x →
    decode (future m x) = answer m x := by
  intro m
  cases m <;> decide

theorem four_short :
    future wv (0,1,0) = (0,2,1,2,0,1) ∧ answer wv (0,1,0)=true ∧
    future wz (0,2,1) = (0,2,1,2,0,2) ∧ answer wz (0,2,1)=false := by decide

/-- The distinction between attempts and actual changes in Proposition 6.5. -/
theorem different_attempt :
    let x := rep 0
    live x ∧ (one wv x).1 = 0 ∧ (one zw (frame x)).1 = 2 ∧
    (event wv x).1 = 2 ∧ (event zw (frame x)).1 = 2 := by decide

set_option maxHeartbeats 8000000 in
theorem onto_live (m : Rule) :
    ∀ y : X, live y → ∃ x : X, live x ∧ event m x = y := by
  cases m <;> decide

theorem preceding_change (m : Rule) (y : X) (h : live y) :
    (∃ x : X, live x ∧ event m x = y) ∧
    ∀ x : X, live x → event m x = y → (answer m y = true ↔ y.1 = x.2.1) := by
  refine ⟨onto_live m y h, ?_⟩
  rintro x hx rfl
  rw [actual_answer m x hx]
  simp [bit]

end CfD.ThreeResponses
