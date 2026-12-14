module

public import CfD.Presentation
public import CfD.ThreeResponses

/-! Least balanced counts on the nine links and other circulations
on precisely the same support. -/

@[expose] public section

namespace CfD.Circulation
open CfD.Network CfD.Network.Edge CfD.Presentation CfD.History CfD.ThreeResponses.Rule

def balanced (n : Edge → Nat) :=
  n ea = n ae ∧ n ea + n ba + n da = n ae + n ab ∧
  n ab + n db = n ba + n bc + n bd ∧ n bc = n cd ∧ n bd + n cd = n da + n db

def lower (e : Edge) : Nat := if e = ab then 2 else 1

theorem attained : balanced lower ∧ ∀ i e, (Selection.circuit i).count e = lower e := by
  refine ⟨by unfold balanced; decide, ?_⟩
  intro i e
  rw [Selection.counts]
  cases e <;> decide

theorem least (n : Edge → Nat) (positive : ∀ e, 0 < n e) (h : balanced n) :
    ∀ e, lower e ≤ n e := by
  obtain ⟨e,a,_⟩ := h
  have b := positive ba
  have d := positive da
  intro i
  have pos := positive i
  unfold lower
  split
  · subst i
    omega
  · exact pos

def exampleWord : Fin 8 → List Edge
  | 0 => [ab, ba, ab, bc, cd, da, ab, ba, ab, bd, da, ab, bd, db, ba, ae, ea]
  | 1 => [ab, bc, cd, db, ba, ab, bd, da, ab, ba, ae, ea]
  | 2 => [ab, bc, cd, db, ba, ab, bd, da, ae, ea]
  | 3 => [ab, bc, cd, db, ba, ab, bd, db, bd, db, bd, da, ab, bd, da, ae, ea]
  | 4 => [ab, bc, cd, da, ab, ba, ab, bd, da, ab, bd, db, ba, ae, ea]
  | 5 => [ab, ba, ab, bc, cd, db, ba, ab, bd, da, ae, ea]
  | 6 => [ab, ba, ab, bc, cd, db, ba, ab, bd, da, ab, ba, ae, ea]
  | 7 => [ab, bc, cd, db, ba, ab, bd, da, ab, ba, ab, ba, ae, ea]

def code : Fin 8 → String
  | 0 => "01212341212412421"
  | 1 => "012342124121"
  | 2 => "0123421241"
  | 3 => "01234212424241241"
  | 4 => "012341212412421"
  | 5 => "012123421241"
  | 6 => "01212342124121"
  | 7 => "01234212412121"

def rule : Fin 8 → ThreeResponses.Rule
  | 0 => vw
  | 1 => vz
  | 2 => wv
  | 3 => wz
  | 4 => zv
  | 5 => zw
  | 6 => wv
  | 7 => zw

set_option maxHeartbeats 5000000 in
theorem words : ∀ i, (exampleWord i).map endpoints = printed (code i) := by decide

theorem covered (e : Edge) : ∀ i, 0 < (exampleWord i).count e := by
  cases e <;> decide

theorem matched (e : Edge) :
    (exampleWord 6).count e = (exampleWord 7).count e ∧
    (exampleWord 7).count e = (if e = ab then 4 else if e = ba then 3 else 1) := by
  cases e <;> decide

set_option maxHeartbeats 30000000 in
theorem realize (i : Fin 8) (x : X) :
    triple (run x (exampleWord i)) = ThreeResponses.one (rule i) (triple x) := by
  obtain ⟨u,v,w,c,d⟩ := x
  revert i u v w c d
  decide

end CfD.Circulation
