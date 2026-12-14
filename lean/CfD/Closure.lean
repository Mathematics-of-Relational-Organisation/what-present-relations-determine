module

public import CfD.ThreeResponses
public import CfD.Support

/-! One and two attempted deliveries already force autonomous exterior
outputs once a varying response depends on just the triple. -/

@[expose] public section

namespace CfD.Closure
open CfD.ThreeResponses

variable {I H : Type*} [Zero H]
abbrev Output (I H : Type*) := I → F → F → H → F

/-- The restriction of a linear exterior row fixing the constants to
zero hidden inputs, after its independence has been established. -/
def Reduced (r : Output I H) (i : I) : Prop :=
  ∃ a b : F, a+b=1 ∧ ∀ v w, r i v w 0 = a*v+b*w

def LinearPart (r : Output I H) :=
  ∀ i, ∃ a b : F, (∀ v w, r i v w 0 = a*v+b*w) ∧
    (∃ h, r i 1 1 h = 1)

theorem reduce (r : Output I H) (lin : LinearPart r) (i : I)
    (fixed : ∀ v w h, r i v w h = r i v w 0) : Reduced r i := by
  obtain ⟨a,b,row,h,e⟩ := lin i
  rw [fixed, row, mul_one, mul_one] at e
  exact ⟨a,b,e,row⟩

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 1200000 in
theorem table : ∀ a b c d : F, a+b=1 → c+d=1 → (a,b) ≠ (c,d) →
    ∃ m : Rule, ∀ v w : F, (a*v+b*w,c*v+d*w) = pair m v w := by
  let code : Fin 6 → Rule := ![.vw,.vz,.wv,.wz,.zv,.zw]
  have all : ∀ a b c d : F, a+b=1 → c+d=1 → (a,b) ≠ (c,d) →
      ∃ m : Fin 6, ∀ v w : F,
        (a*v+b*w,c*v+d*w) = pair (code m) v w := by unfold code; decide
  intro a b c d p q ne
  obtain ⟨m,h⟩ := all a b c d p q ne
  exact ⟨code m,h⟩

/-- The second delivery uses the new partner value u, the new third
value s and whatever hidden coordinates the exterior has left. -/
theorem six (r s : Output I H) (rest : I → F → F → F → H → H)
    (linR : LinearPart r) (linS : LinearPart s)
    (distinct : ∀ i, ∃ v w h, r i v w h ≠ s i v w h)
    (varies : ∃ i v w h, r i v w h ≠ v)
    (oneStep : ∀ i v w h, r i v w h = r i v w 0)
    (twoSteps : ∀ i j u v w h, r j u (s i v w h) (rest i u v w h) =
      r j u (s i v w 0) (rest i u v w 0)) :
    ∀ i, ∃ m : Rule, ∀ v w h, (r i v w h, s i v w h) = pair m v w := by
  obtain ⟨j,x,y,z,ne⟩ := varies
  obtain ⟨p,q,sum,row⟩ := reduce r linR j (oneStep j)
  have nz : q ≠ 0 := by
    intro h
    rw [h,add_zero] at sum
    exact ne (by rw [oneStep, row, sum, h, one_mul, zero_mul, add_zero])
  intro i
  have fixed (v w : F) (h : H) : s i v w h = s i v w 0 := by
    have e := twoSteps i j 0 v w h
    rw [oneStep j _ _ (rest i 0 v w h), oneStep j _ _ (rest i 0 v w 0), row, row] at e
    exact mul_left_cancel₀ nz (add_left_cancel e)
  obtain ⟨a,b,ab,f⟩ := reduce r linR i (oneStep i)
  obtain ⟨c,d,cd,g⟩ := reduce s linS i fixed
  have diff : (a,b) ≠ (c,d) := by
    rintro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨v,w,h,e⟩ := distinct i
    exact e (by rw [oneStep, fixed, f, g])
  obtain ⟨m,hm⟩ := table a b c d ab cd diff
  exact ⟨m,fun v w h => by rw [oneStep, fixed, f, g, hm]⟩

/-- The full coordinate model. The two membership hypotheses identify
the actual first and second increment rows in the records. Neither gives
independence of the hidden coordinates, which follows from erasure. -/
theorem from_records {R : Type*} [Fintype R] [DecidableEq R]
    (e a b : R) (ne : e ≠ a) (encode : F → F → F → H → R → F)
    (front : ∀ u v w h, encode u v w h e = u ∧
      encode u v w h a = v ∧ encode u v w h b = w)
    (r s : Output I H) (rest : I → F → F → F → H → H)
    (linR : LinearPart r) (linS : LinearPart s)
    (distinct : ∀ i, ∃ v w h, r i v w h ≠ s i v w h)
    (varies : ∃ i v w h, r i v w h ≠ v)
    (rows : List I → List (Support.Row R))
    (first : ∀ i, ∃ f ∈ rows [i], ∀ u v w h, f (encode u v w h) = u - r i v w h)
    (second : ∀ i j, ∃ f ∈ rows [i,j], ∀ u v w h,
      f (encode u v w h) = (-u-r i v w h) - r j u (s i v w h) (rest i u v w h))
    (ok : Support.enough rows e a {e,a,b}) :
    ∀ i, ∃ m : Rule, ∀ v w h, (r i v w h, s i v w h) = pair m v w := by
  have agree (u v w : F) (h : H) (k : R) (hk : k ∈ ({e,a,b} : Set R)) :
      encode u v w h k = encode u v w 0 k := by
    obtain ⟨p,q,t⟩ := front u v w h
    obtain ⟨p',q',t'⟩ := front u v w 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    · exact p.trans p'.symm
    · exact q.trans q'.symm
    · exact t.trans t'.symm
  have fixed (u v w : F) (h : H) :=
    Support.determined rows ne {e,a,b} (by simp) (by simp) ok _ _ (agree u v w h)
  have firstFixed (i : I) (v w : F) (h : H) : r i v w h = r i v w 0 := by
    obtain ⟨f,hf,eq⟩ := first i
    have H₁ := fixed 0 v w h [i] f hf
    rw [eq,eq] at H₁
    exact sub_right_injective H₁
  apply six r s rest linR linS distinct varies firstFixed
  intro i j u v w h
  obtain ⟨f,hf,eq⟩ := second i j
  have H₂ := fixed u v w h [i,j] f hf
  rw [eq,eq,firstFixed i v w h] at H₂
  exact sub_right_injective H₂

theorem autonomous {Y : Type*} (project : Y → X) (step : I → Y → Y)
    (law : I → Rule) (h : ∀ i x, project (step i x) = one (law i) (project x))
    (is : List I) (x y : Y) (agree : project x = project y) :
    project (is.foldl (fun z i => step i z) x) =
      project (is.foldl (fun z i => step i z) y) := by
  induction is generalizing x y with
  | nil => exact agree
  | cons i is ih =>
    apply ih
    rw [h, h, agree]

end CfD.Closure
