module

public import CfD.Selection
public import CfD.Separation
public import CfD.Exchange

/-! The printed digits specify directed edges. Move the opening reply
to the end when evaluating from one post - reply slice to the next. -/

@[expose] public section

namespace CfD.Presentation
open CfD.Network CfD.Selection CfD.History Route

def printed (s : String) : List (Char × Char) :=
  let sources := s.toList
  let closed := sources.zip (sources.drop 1 ++ sources.take 1)
  closed.drop 1 ++ closed.take 1

def shortCode : Index → String
  | 0 => "0121234241"
  | 1 => "0121242341"
  | 2 => "0123412421"
  | 3 => "0123421241"
  | 4 => "0123424121"
  | 5 => "0124123421"
  | 6 => "0124212341"
  | 7 => "0124234121"

def longCode : Route → String
  | A => "01212342412421"
  | B => "01234121242421"
  | C => "01212423412421"
  | D => "01212123424241"
  | F => "01242341212421"
  | G => "01242123424121"

set_option maxHeartbeats 3000000 in
theorem short_table : ∀ i, (circuit i).map endpoints = printed (shortCode i) := by decide

theorem long_table (i : Route) : (word i).map endpoints = printed (longCode i) := by
  cases i <;> decide

/-- The next F and G visits are both live. The current increment is the
previous one at either next visit. Only G cancels it. -/
theorem next_returns :
    inc origin = 2 ∧ inc (next F origin) = 2 ∧ inc (next G origin) = 1 ∧
    Prior (priorMap F G) inc (next F origin) (inc origin) ∧
    Prior (priorMap F G) inc (next G origin) (inc origin) ∧
    inc origin + inc (next F origin) ≠ 0 ∧ inc origin + inc (next G origin) = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · exact Prior.hit (back := priorMap F G) (inc := inc) false (next F origin) (by decide)
  · exact Prior.hit (back := priorMap F G) (inc := inc) true (next G origin) (by decide)

theorem same_turn : ∀ t, turn t = Leaf.shift t := by decide

/-- Realize the reciprocal architecture on the actual fourth word. -/
abbrev Exterior := K × K × K × K

def fourth : Unit → Equiv.Perm (K × Exterior) := fun _ =>
  { toFun := go 3
    invFun := fun x => run x (circuit 3).reverse
    left_inv := fun x => reverse_run x _
    right_inv := fun x => by
      simpa only [go, List.reverse_reverse] using reverse_run x (circuit 3).reverse }

def partner (z : Exterior) := z.1
def witness (z : Exterior) := z.2.1

theorem fourth_law :
    Exchange.Law fourth partner witness (fun _ => witness) (fun _ => partner) := by
  rintro i ⟨u, v, w, c, d⟩
  have h := (reduced u v w c d).2
  have comm : ∀ a b : K, -a - b = -b - a := by decide
  exact ⟨(congrArg Prod.fst h).trans (comm u w), congrArg (fun x => x.2.1) h,
    congrArg (fun x => x.2.2) h⟩

theorem fourth_reliable : Exchange.Reliable fourth partner witness :=
  Exchange.exchange_suffices fourth_law (fun _ _ => ⟨rfl, rfl⟩)

end CfD.Presentation
