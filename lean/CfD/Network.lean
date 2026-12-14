module

public import CfD.History
public import Mathlib.Data.List.Perm.Basic

/-! Six closed words with the very same directed counts. Each list begins
just after the reply and ends with the next reply. -/

@[expose] public section

namespace CfD.Network
open CfD.History

abbrev X := K × K × K × K × K

-- Omit the compiler's unsafe constructor-index accelerator.
set_option genCtorIdx false in
inductive Edge
  | ea | ab | ba | bd | bc | cd | db | da | ae
open Edge

def endpoints : Edge → Char × Char
  | .ea => ('0', '1')
  | .ae => ('1', '0')
  | .ab => ('1', '2')
  | .ba => ('2', '1')
  | .bc => ('2', '3')
  | .bd => ('2', '4')
  | .cd => ('3', '4')
  | .da => ('4', '1')
  | .db => ('4', '2')

theorem endpoints_injective : Function.Injective endpoints := by
  intro a b
  cases a <;> cases b <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)

instance : DecidableEq Edge := fun a b =>
  if h : endpoints a = endpoints b then isTrue (endpoints_injective h)
  else isFalse (fun e => h (congrArg endpoints e))

def hit (x : X) (h : Edge) : X :=
  let (u, v, w, c, d) := x
  match h with
  | ea => (u,-u-v,w,c,d)
  | ab => (u,v,-v-w,c,d)
  | ba => (u,-w-v,w,c,d)
  | bd => (u,v,w,c,-w-d)
  | bc => (u,v,w,-w-c,d)
  | cd => (u,v,w,c,-c-d)
  | db => (u,v,-d-w,c,d)
  | da => (u,-d-v,w,c,d)
  | ae => (-v-u,v,w,c,d)

def run (x : X) (g : List Edge) := g.foldl hit x

theorem involution (x : X) (h : Edge) : hit (hit x h) h = x := by
  have t : ∀ a b : K, -a - (-a - b) = b := by decide
  obtain ⟨u, v, w, c, d⟩ := x
  cases h <;> simp only [hit, t]

theorem reverse_run (x : X) (g : List Edge) : run (run x g) g.reverse = x := by
  unfold run
  induction g generalizing x with
  | nil => rfl
  | cons i t ih => rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, ih]
                   exact involution x i

set_option genCtorIdx false in
inductive Route
  | A | B | C | D | F | G
open Route

def word : Route → List Edge
  | A => [ab, ba, ab, bc, cd, db, bd, da, ab, bd, db, ba, ae, ea]
  | B => [ab, bc, cd, da, ab, ba, ab, bd, db, bd, db, ba, ae, ea]
  | C => [ab, ba, ab, bd, db, bc, cd, da, ab, bd, db, ba, ae, ea]
  | D => [ab, ba, ab, ba, ab, bc, cd, db, bd, db, bd, da, ae, ea]
  | F => [ab, bd, db, bc, cd, da, ab, ba, ab, bd, db, ba, ae, ea]
  | G => [ab, bd, db, ba, ab, bc, cd, db, bd, da, ab, ba, ae, ea]

def next (m : Route) (x : X) := run x (word m)
def back (m : Route) (x : X) := run x (word m).reverse

theorem inverse (m : Route) (x : X) : back m (next m x) = x ∧ next m (back m x) = x :=
  ⟨reverse_run x _, by simpa only [List.reverse_reverse, next, back] using reverse_run x (word m).reverse⟩

def countWord : List Edge := [ea, ae, ab, ab, ab, ba, ba, bc, bd, bd, cd, da, db, db]

theorem counts (m : Route) (e : Edge) : (word m).count e = countWord.count e := by
  cases m <;> cases e <;> decide

def inc (x : X) : K := x.1 - x.2.1
def triple (x : X) := (x.1, x.2.1, x.2.2.1)
def turn (t : K × K × K) := (-t.1 - t.2.2, t.1, t.2.1)
def origin : X := (0, 1, 0, 0, 0)

/-- The receiver and partner exchange roles at the final two contacts. -/
theorem cal (m : Route) (x : X) : inc x = x.1 - (back m x).1 := by
  have k : ∀ u v : K, -(-u - v) - u = v := by decide
  obtain ⟨u, v, w, c, d⟩ := x
  cases m <;> exact congrArg (fun t => u - t) (k u v).symm

set_option maxHeartbeats 8000000 in
theorem first_three : ∀ u v w c d : K,
    let x : X := (u, v, w, c, d)
    triple (next A x) = turn (triple x) ∧ triple (next B x) = turn (triple x) ∧
    triple (next C x) = (-u - w, u, v + c - d) := by decide

theorem different_exterior :
    next A origin = (0, 0, 1, 2, 2) ∧ next B origin = (0, 0, 1, 1, 0) ∧
    next C origin = (0, 0, 1, 0, 1) ∧ next D origin = (2, 0, 0, 0, 0) ∧
    next F origin = (2, 0, 2, 0, 1) ∧ next G origin = (1, 0, 1, 2, 1) := by decide

end CfD.Network
