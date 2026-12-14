module

public import CfD.Selection

/-! All variables use the post-reply slice, including the partner v.
Here d resets at a lap boundary. Nothing is assumed about intermediate reads. -/

@[expose] public section

namespace CfD.Renewal
open CfD.History CfD.Network CfD.Selection

def step (x : X) : X :=
  let (u,v,w,c,d) := x
  (-u-w,u,v,v+w-c,w-c+d)

def gap (x : X) := x.1 - x.2.2.1
def offset (x : X) := x.2.2.2.1 - x.2.2.1
def charge (x : X) := x.1 - x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2
def last (x : X) := x.2.2.2.2
def left (x : X) := x.2.2.2.1 - last x
def right (x : X) := x.2.1 - last x
def restricted (x : X) := offset x = 0 ∧ charge x = 0
def renews (x : X) := left (step x) = right x ∧ right (step x) = left x + right x

set_option maxHeartbeats 6000000 in
theorem lap : ∀ u v w c d : K, go 3 (u,v,w,c,d) = step (u,v,w,c,d) := by decide

set_option maxHeartbeats 4000000 in
theorem transfer : ∀ u v w c d : K, let x := (u,v,w,c,d)
    charge (step x) = charge x ∧ offset (step x) = -offset x ∧
    last (step x) = last x - offset x ∧ left (step x) = right x ∧
    right (step x) = left x + gap x ∧ right x = gap x + offset x - charge x := by decide

set_option maxHeartbeats 4000000 in
theorem exact (x : X) : renews x ∧ renews (step x) ↔ restricted x := by
  obtain ⟨u,v,w,c,d⟩ := x
  unfold renews restricted
  revert u v w c d
  decide

theorem invariant (x : X) : restricted (step x) ↔ restricted x := by
  obtain ⟨u,v,w,c,d⟩ := x
  obtain ⟨h,k,_⟩ := transfer u v w c d
  unfold restricted
  rw [h,k,neg_eq_zero]

theorem characterization : ∀ u v w c d : K,
    (c-w=0 ∧ u-v+w+c+d=0) ↔ (c=w ∧ d=v+w-u) := by decide

theorem readout : ∀ u v w : K, let x := (u,v,w,w,v+w-u)
    left x = inc x ∧ right x = gap x ∧ last (step x) = last x ∧
    ((u ≠ v ∨ u ≠ w) → (right x = 0 ↔ inc x ≠ 0 ∧ u=w)) := by decide

end CfD.Renewal
