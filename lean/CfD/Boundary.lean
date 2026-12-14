module

public import Mathlib.Data.Set.Basic

/-! What follows from one receiving role and from a proposed side's incident links. -/
@[expose] public section

namespace CfD.Boundary
variable {V L M : Type*}

def Incident (s : Set V) (w v : V → V → L) : Prop :=
  ∀ i j, i ∈ s ∨ j ∈ s → w i j = v i j

def Crossing (s : Set V) (w v : V → V → L) : Prop :=
  ∀ i j, (i ∈ s ∧ j ∉ s) ∨ (j ∈ s ∧ i ∉ s) → w i j = v i j

def LocalTest (p : Set V → (V → V → L) → Prop) : Prop :=
  ∀ s w v, Crossing s w v → (p s w ↔ p s v)

theorem smaller {s t : Set V} {w v : V → V → L}
    (a : Incident s w v) (b : t ⊆ s) : Crossing t w v := by
  rintro i j (⟨h,_⟩|⟨h,_⟩)
  · exact a i j (Or.inl (b h))
  · exact a i j (Or.inr (b h))

theorem all_inside (p : Set V → (V → V → L) → Prop) (loc : LocalTest p)
    {s : Set V} {w v : V → V → L} (a : Incident s w v) :
    ∀ t, t ⊆ s → (p t w ↔ p t v) :=
  fun t b => loc t w v (smaller a b)

def Minimal (p : Set V → (V → V → L) → Prop) (eligible : Set V → Prop)
    (s : Set V) (w : V → V → L) :=
  eligible s ∧ p s w ∧ ∀ t, t ⊂ s → eligible t → ¬ p t w

theorem certificate (p : Set V → (V → V → L) → Prop) (loc : LocalTest p)
    (eligible : Set V → Prop) {s : Set V} {w v : V → V → L} (a : Incident s w v) :
    Minimal p eligible s w ↔ Minimal p eligible s v := by
  have e := all_inside p loc a
  unfold Minimal
  rw [e s (fun _ h => h)]
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    forall_congr' (fun t => forall_congr' (fun h =>
      forall_congr' (fun _ => not_congr (e t h.1))))))

/-- A rectangle of directed links factors through a single intermediary. -/
def Rect (r : V → V → Prop) :=
  ∀ i j k l, r i j → r k l → r i l

theorem one_port (r : V → V → Prop) :
    Rect r ↔ ∃ a b : V → Prop, ∀ i j, r i j ↔ a i ∧ b j := by
  constructor
  · intro h
    exact ⟨fun i => ∃ j, r i j, fun j => ∃ i, r i j, fun i j =>
      ⟨fun p => ⟨⟨j,p⟩,⟨i,p⟩⟩, by
        rintro ⟨⟨k,p⟩,⟨l,q⟩⟩
        exact h i k l j p q⟩⟩
  · rintro ⟨a,b,e⟩ i j k l p q
    exact (e i l).mpr ⟨((e i j).mp p).1, ((e k l).mp q).2⟩

-- u,v,w,d,e have numbers 0,1,2,3,4. Close each walk at e.
abbrev Link := Nat × Nat

def walk (endings : List Nat) : List Link :=
  let p := [4,0,1,2,4,0,2,4,0,4] ++ endings
  p.zip (p.tail ++ [4])

def crossing (links : List Link) (side : Link) (outward : Bool) :=
  let inside := fun i => i == side.1 || i == side.2
  links.filter fun ij => inside ij.1 == outward && inside ij.2 != outward

def rectangle (links : List Link) :=
  links.all fun ij => links.all fun kl => links.contains (ij.1,kl.2)

def passes (links : List Link) (s : Link) :=
  rectangle (crossing links s true) && rectangle (crossing links s false)

def sides : List Link := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

theorem exhaustive : ∀ i j : Fin 5, i < j → (i.val,j.val) ∈ sides := by decide

def solutions (tail : List Nat) := sides.filter (passes (walk tail))
def seen (tail : List Nat) := (walk tail).map fun ij =>
  if ij.1 < 2 ∨ ij.2 < 2 then some ij else none

set_option maxHeartbeats 2000000 in
theorem divisions : solutions [2,4,3] = [(3,4)] ∧
    solutions [2,3,2] = [(2,3)] ∧ solutions [3,2,3] = [] := by decide

theorem indistinguishable : seen [2,4,3] = seen [2,3,2] ∧
    seen [2,3,2] = seen [3,2,3] := by decide

theorem same_memory (f : M → Option Link → M) (m : M) (n : Nat) :
    (List.replicate n (seen [2,4,3])).flatten.foldl f m =
    (List.replicate n (seen [2,3,2])).flatten.foldl f m := by
  rw [indistinguishable.1]

end CfD.Boundary
