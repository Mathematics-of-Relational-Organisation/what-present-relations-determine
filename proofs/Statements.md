# Formal statements for What Present Relations Determine

Each entry gives the Lean type with implicit binders exposed, its source module and its transitive axiom dependencies. The [selection](selection.tsv) groups theorems by a stable key such as `matched-horizons`. The [concordance](addresses.tsv) connects that key to the current and previous printed numbers. The [proof guide](README.md) identifies additional written steps.

A0 is the proposition `CfD.Existence.present E` in [Existence.lean](../lean/CfD/Existence.lean). The reader supplies its witness where required. No Lean axiom asserts A0.

The book numbers the short routes from 1. Lean uses `Fin 8` beginning at 0. The extra roles b, c and d have indices 0, 1 and 2 in this list. The book writes their values as w, y and t. Both `K` and `F` denote `ZMod 3`.

<a id="run-lengths"></a>

## Theorem 2.1 — A single kind of encounter

[CfD.Unary.lean](../lean/CfD/Unary.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Unary.contrast_iff : ∀ {p : ℕ → Prop}, CfD.Unary.Down p → (CfD.Unary.Contrast p ↔ p 2 ∧ ∃ n, ¬p n)
```

[CfD.Unary.lean](../lean/CfD/Unary.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Unary.first_failure : ∀ {p : ℕ → Prop}, CfD.Unary.Down p → p 0 → (∃ n, ¬p n) → ∃ b, ∀ (n : ℕ), p n ↔ n ≤ b
```

[CfD.Unary.lean](../lean/CfD/Unary.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Unary.shortest : ∀ {p : ℕ → Prop} (b i j : ℕ),
  i < j →
    j ≤ b →
      (∀ (n : ℕ), p n ↔ n ≤ b) → (p (i + (b + 1 - j)) ∧ ¬p (j + (b + 1 - j))) ∧ ∀ k < b + 1 - j, p (i + k) ∧ p (j + k)
```

[CfD.Unary.lean](../lean/CfD/Unary.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Unary.exact_roles : ∀ {p : ℕ → Prop} (b : ℕ),
  (∀ (n : ℕ), p n ↔ n ≤ b) → ∀ (i j : ℕ), p i → p j → (CfD.Unary.Same p i j ↔ i = j)
```

[CfD.Unary.lean](../lean/CfD/Unary.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Unary.state_injective : ∀ {p : ℕ → Prop} {S : Type u_1} {b : ℕ},
  (∀ (n : ℕ), p n ↔ n ≤ b) →
    ∀ (state : ℕ → S) (predict : S → ℕ → Prop),
      (∀ (i : ℕ), 0 < i → p i → ∀ (k : ℕ), 0 < k → (predict (state i) k ↔ p (i + k))) →
        ∀ {i j : ℕ}, 0 < i → 0 < j → p i → p j → state i = state j → i = j
```

<a id="joins"></a>

## Theorem 2.2 — Roles from joins

[CfD.Routing.lean](../lean/CfD/Routing.lean) · Logical axioms used — none

```lean
@CfD.Routing.rectangle_of_roles : ∀ {A : Type u_1} {B : Type u_2} {C : A → A → Prop} (s t : A → B),
  (∀ (x y : A), C x y ↔ t x = s y) → CfD.Routing.rectangle C
```

[CfD.Routing.lean](../lean/CfD/Routing.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Routing.recover_roles : ∀ {A : Type u_1} {C : A → A → Prop},
  CfD.Routing.pred C → (CfD.Routing.rectangle C ↔ ∃ s, ∀ (x y : A), C x y ↔ CfD.Routing.future C x = s y)
```

[CfD.Routing.lean](../lean/CfD/Routing.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Routing.equality_of_roles : ∀ {A : Type u_1} {B : Type u_2} {C : A → A → Prop} {a b : A} (s t : A → B),
  (∀ (x y : A), C x y ↔ t x = s y) →
    (∀ (x : A), ∃ y, C x y) → (t a = t b ↔ CfD.Routing.future C a = CfD.Routing.future C b)
```

<a id="recovery-renewal"></a>

## Theorem 2.3 — Recovery and renewal

[CfD.Observation.lean](../lean/CfD/Observation.lean) · Logical axioms used — Classical.choice

```lean
@CfD.Profiles.factor_iff : ∀ {X : Type u_1} {O : Type u_2} {Y : Type u_3} (obs : X → O) (q : X → Y),
  (∃ d, ∀ (x : X), d ⟨obs x, ⋯⟩ = q x) ↔ CfD.Profiles.fibres obs q
```

[CfD.Observation.lean](../lean/CfD/Observation.lean) · Logical axioms used — Classical.choice

```lean
@CfD.Profiles.factor_injective : ∀ {X : Type u_1} {O : Type u_2} {R : Type u_3} {Y : Type u_4} (obs : X → O) (q : X → Y)
  (f : Y → R), Function.Injective f → ((∃ d, ∀ (x : X), d ⟨obs x, ⋯⟩ = f (q x)) ↔ CfD.Profiles.fibres obs q)
```

[CfD.Observation.lean](../lean/CfD/Observation.lean) · Logical axioms used — Classical.choice

```lean
@CfD.Profiles.common_decoder : ∀ {I : Type u_1} {O : Type u_2} {Y : Type u_3} {P : I → Type u_4}
  (obs : (i : I) → P i → O) (q : (i : I) → P i → Y),
  (∃ d, ∀ (i : I) (x : P i), d ⟨obs i x, ⋯⟩ = q i x) ↔
    ∀ (i j : I) (x : P i) (y : P j), obs i x = obs j y → q i x = q j y
```

[CfD.Profiles.lean](../lean/CfD/Profiles.lean) · Logical axioms used — Quot.sound

```lean
@CfD.Profiles.sufficient : ∀ {X : Type u_1} {I : Type u_2} {Y : Type u_3} (step : I → X → X) (q : X → Y),
  CfD.Profiles.Tracks step q (CfD.Profiles.response step q)
```

[CfD.Profiles.lean](../lean/CfD/Profiles.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Profiles.minimal : ∀ {X : Type u_1} {I : Type u_2} {R : Type u_3} {Y : Type u_4} (step : I → X → X) (q : X → Y)
  (r : X → R), CfD.Profiles.Tracks step q r → CfD.Profiles.fibres r (CfD.Profiles.response step q)
```

[CfD.Profiles.lean](../lean/CfD/Profiles.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Profiles.present_iff : ∀ {X : Type u_1} {I : Type u_2} {O : Type u_3} {Y : Type u_4} (step : I → X → X) (q : X → Y)
  (obs : X → O),
  (∃ r, CfD.Profiles.fibres obs r ∧ CfD.Profiles.Tracks step q r) ↔
    CfD.Profiles.fibres obs (CfD.Profiles.response step q)
```

[CfD.Profiles.lean](../lean/CfD/Profiles.lean) · Logical axioms used — propext

```lean
@CfD.Profiles.reader_predicts : ∀ {X : Type u_1} {I : Type u_2} {A : Type u_3} {O : Type u_4} {R : Type u_5}
  {Y : Type u_6} (step : I → X → X) (label : I → A) (q : X → Y) (obs : X → O) (r : X → R),
  CfD.Profiles.Reader step label q obs r → CfD.Profiles.Determined step label q obs
```

[CfD.Profiles.lean](../lean/CfD/Profiles.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Profiles.least_reader : ∀ {X : Type u_1} {I : Type u_2} {A : Type u_3} {O : Type u_4} {R : Type u_5} {Y : Type u_6}
  (step : I → X → X) (label : I → A) (q : X → Y) (obs : X → O) (r : X → R),
  CfD.Profiles.Reader step label q obs r → CfD.Profiles.fibres r (CfD.Profiles.response step q)
```

[CfD.Profiles.lean](../lean/CfD/Profiles.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Profiles.two_tests : ∀ {X : Type u_1} {I : Type u_2} {A : Type u_3} {O : Type u_4} {Y : Type u_5}
  (step : I → X → X) (label : I → A) (q : X → Y) (obs : X → O),
  CfD.Profiles.Determined step label q obs ↔
    CfD.Profiles.fibres obs (CfD.Profiles.response step q) ∧
      ∀ (x : X) (i j : I),
        label i = label j → CfD.Profiles.response step q (step i x) = CfD.Profiles.response step q (step j x)
```

[CfD.Profiles.lean](../lean/CfD/Profiles.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Profiles.canonical_reader : ∀ {X : Type u_1} {I : Type u_2} {A : Type u_3} {O : Type u_4} {Y : Type u_5}
  (step : I → X → X) (label : I → A) (q : X → Y) (obs : X → O),
  CfD.Profiles.Determined step label q obs ↔ CfD.Profiles.Reader step label q obs (CfD.Profiles.response step q)
```

<a id="forget-route"></a>

## Corollary 2.4 — When the route can be forgotten

[CfD.Profiles.lean](../lean/CfD/Profiles.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Profiles.route_iff : ∀ {X : Type u_1} {I : Type u_2} {Y : Type u_3} (step : I → X → X) (q : X → Y),
  (∀ (i j : I) (x : X), CfD.Profiles.response step q (step i x) = CfD.Profiles.response step q (step j x)) ↔
    ∀ (x : X) (w v : List I), w.length = v.length → CfD.Profiles.response step q x w = CfD.Profiles.response step q x v
```

<a id="common-questions"></a>

## Theorem 2.5 — All common questions

[CfD.CommonQuestions.lean](../lean/CfD/CommonQuestions.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.CommonQuestions.label_free : ∀ {X : Type u_1} {I : Type u_2} (step : I → X → X) (i j : I)
  (c : CfD.CommonQuestions.Common step), CfD.CommonQuestions.onCommon step i c = CfD.CommonQuestions.onCommon step j c
```

[CfD.CommonQuestions.lean](../lean/CfD/CommonQuestions.lean) · Logical axioms used — Quot.sound

```lean
@CfD.CommonQuestions.all_common : ∀ {X : Type u_1} {I : Type u_2} {Y : Type u_3} (step : I → X → X) (q : X → Y),
  (∀ (x : X) (s t : List I),
      s.length = t.length → CfD.Profiles.response step q x s = CfD.Profiles.response step q x t) ↔
    ∃ f, ∀ (x : X), q x = f (CfD.CommonQuestions.summary step x)
```

[CfD.CommonQuestions.lean](../lean/CfD/CommonQuestions.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.CommonQuestions.profile_criterion : ∀ {X : Type u_1} {I : Type u_2} {Y : Type u_3} (step : I → X → X) (q : X → Y),
  (∀ (i j : I) (x : X), CfD.Profiles.response step q (step i x) = CfD.Profiles.response step q (step j x)) ↔
    ∃ f, ∀ (x : X), q x = f (CfD.CommonQuestions.summary step x)
```

<a id="inverse-profiles"></a>

## Proposition 2.6 — What can be run backwards

[CfD.Continuing.lean](../lean/CfD/Continuing.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Continuing.past : ∀ {X : Type u_1} {Y : Type u_2} [Finite X] (f : X ≃ X) {obs : X → Y} {x y : X},
  CfD.Continuing.Same (⇑f) obs x y → CfD.Continuing.Same (⇑f) obs (f.symm x) (f.symm y)
```

[CfD.Continuing.lean](../lean/CfD/Continuing.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Continuing.return_value : ∀ {X : Type u_1} {Y : Type u_2} [Finite X] (f : X ≃ X) {obs : X → Y} {x y : X},
  CfD.Continuing.Same (⇑f) obs x y → (obs x = obs (f.symm (f.symm x)) ↔ obs y = obs (f.symm (f.symm y)))
```

[CfD.Continuing.lean](../lean/CfD/Continuing.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Continuing.inverse_closed : ∀ {X : Type u_1} [Finite X] (f : X ≃ X) (R : X → X → Prop),
  (∀ (x y : X), R x y → R (f x) (f y)) → ∀ (x y : X), R x y → R (f.symm x) (f.symm y)
```

[CfD.Continuing.lean](../lean/CfD/Continuing.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Continuing.unreported : ∀ {X : Type u_1} {A : Type u_2} [Finite X] (f : A → X ≃ X) (R : X → X → Prop),
  (∀ (i : A) (x y : X), R x y → R ((f i) x) ((f i) y)) →
    ((∀ (i j : A) (x y : X), R x y → R ((f i).symm x) ((f j).symm y)) ↔
      ∀ (i j : A) (x y : X), R x y → R ((f i) x) ((f j) y))
```

<a id="matched-horizons"></a>

## Theorem 2.7 — Agreement in both directions

[CfD.Horizons.lean](../lean/CfD/Horizons.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Horizons.backwards : ∀ {X : Type u_1} {I : Type u_2} {A : Type u_3} {Y : Type u_4} [Finite X]
  (f : I → Equiv.Perm X) (label : I → A) (q : X → Y) {x y : X},
  CfD.Horizons.Match (fun i => ⇑(f i)) label q x y → CfD.Horizons.Match (fun i => ⇑(Equiv.symm (f i))) label q x y
```

[CfD.Horizons.lean](../lean/CfD/Horizons.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Horizons.matched_words : ∀ {X : Type u_1} {I : Type u_2} {A : Type u_3} {Y : Type u_4} [Finite X]
  (f : I → Equiv.Perm X) (label : I → A) (q : X → Y) (x y : X),
  CfD.Horizons.Match (fun i => ⇑(f i)) label q x y ↔ CfD.Horizons.Match (fun i => ⇑(Equiv.symm (f i))) label q x y
```

[CfD.Horizons.lean](../lean/CfD/Horizons.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Horizons.determined_iff : ∀ {X : Type u_1} {I : Type u_2} {A : Type u_3} {Y : Type u_4} {O : Type u_5} [Finite X]
  (f : I → Equiv.Perm X) (label : I → A) (q : X → Y) (obs : X → O),
  CfD.Profiles.Determined (fun i => ⇑(f i)) label q obs ↔
    CfD.Profiles.Determined (fun i => ⇑(Equiv.symm (f i))) label q obs
```

<a id="directed-splits"></a>

## Proposition 2.8 — Whose information identifies the division

[CfD.Boundary.lean](../lean/CfD/Boundary.lean) · Logical axioms used — none

```lean
@CfD.Boundary.one_port : ∀ {V : Type u_1} (r : V → V → Prop),
  CfD.Boundary.Rect r ↔ ∃ a b, ∀ (i j : V), r i j ↔ a i ∧ b j
```

[CfD.Boundary.lean](../lean/CfD/Boundary.lean) · Logical axioms used — none

```lean
@CfD.Boundary.all_inside : ∀ {V : Type u_1} {L : Type u_2} (p : Set V → (V → V → L) → Prop),
  CfD.Boundary.LocalTest p → ∀ {s : Set V} {w v : V → V → L}, CfD.Boundary.Incident s w v → ∀ t ⊆ s, p t w ↔ p t v
```

[CfD.Boundary.lean](../lean/CfD/Boundary.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Boundary.certificate : ∀ {V : Type u_1} {L : Type u_2} (p : Set V → (V → V → L) → Prop),
  CfD.Boundary.LocalTest p →
    ∀ (eligible : Set V → Prop) {s : Set V} {w v : V → V → L},
      CfD.Boundary.Incident s w v → (CfD.Boundary.Minimal p eligible s w ↔ CfD.Boundary.Minimal p eligible s v)
```

[CfD.Boundary.lean](../lean/CfD/Boundary.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.Boundary.exhaustive : ∀ (i j : Fin 5), i < j → (↑i, ↑j) ∈ CfD.Boundary.sides
```

[CfD.Boundary.lean](../lean/CfD/Boundary.lean) · Logical axioms used — none

```lean
CfD.Boundary.divisions : CfD.Boundary.solutions [2, 4, 3] = [(3, 4)] ∧
  CfD.Boundary.solutions [2, 3, 2] = [(2, 3)] ∧ CfD.Boundary.solutions [3, 2, 3] = []
```

[CfD.Boundary.lean](../lean/CfD/Boundary.lean) · Logical axioms used — none

```lean
CfD.Boundary.indistinguishable : CfD.Boundary.seen [2, 4, 3] = CfD.Boundary.seen [2, 3, 2] ∧
  CfD.Boundary.seen [2, 3, 2] = CfD.Boundary.seen [3, 2, 3]
```

[CfD.Boundary.lean](../lean/CfD/Boundary.lean) · Logical axioms used — none

```lean
@CfD.Boundary.same_memory : ∀ {M : Type u_1} (f : M → Option CfD.Boundary.Link → M) (m : M) (n : ℕ),
  List.foldl f m (List.replicate n (CfD.Boundary.seen [2, 4, 3])).flatten =
    List.foldl f m (List.replicate n (CfD.Boundary.seen [2, 3, 2])).flatten
```

<a id="response-law"></a>

## Theorem 3.1 — Classification of the response

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.transport : ∀ {X : Type u_1} {a b c d : X}, a ≠ b → c ≠ d → ∃ σ, σ a = c ∧ σ b = d
```

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.three : ∀ {X : Type u_1} {L : X → X → X},
  CfD.Forms.Covariant L → CfD.Forms.Joint L → ∃ a b c, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ ∀ (z : X), z = a ∨ z = b ∨ z = c
```

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.diagonal : ∀ {X : Type u_1} {L : X → X → X}, CfD.Forms.Covariant L → CfD.Forms.Joint L → ∀ (a : X), L a a = a
```

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.third : ∀ {X : Type u_1} {L : X → X → X},
  CfD.Forms.Covariant L → CfD.Forms.Joint L → ∀ {a b z : X}, a ≠ b → z ≠ a → z ≠ b → L a b = z
```

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Forms.example_three : CfD.Forms.Covariant CfD.Forms.op ∧ CfD.Forms.Joint CfD.Forms.op
```

<a id="two-encounters"></a>

## Proposition 3.2 — Comparison by two encounters

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.symmetric : ∀ {X : Type u_1} {L : X → X → X},
  CfD.Forms.Covariant L → CfD.Forms.Joint L → ∀ (a b : X), L a b = L b a
```

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.involutive : ∀ {X : Type u_1} {L : X → X → X},
  CfD.Forms.Covariant L → CfD.Forms.Joint L → ∀ (a : X), Function.Involutive (L a)
```

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.coherence : ∀ {X : Type u_1} {L : X → X → X},
  CfD.Forms.Covariant L → CfD.Forms.Joint L → ∀ (a b r : X), L a (L b r) = L (L a b) (L a r)
```

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.compare : ∀ {X : Type u_1} {L : X → X → X},
  CfD.Forms.Covariant L → CfD.Forms.Joint L → ∀ (a b r : X), L b (L a r) = r ↔ a = b
```

[CfD.Forms.lean](../lean/CfD/Forms.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Forms.same_score : ∀ {X : Type u_1} {L : X → X → X} {A : Type u_2} [inst : AddGroup A],
  CfD.Forms.Covariant L →
    CfD.Forms.Joint L → ∀ (v : X → A), (∀ (a r : X), v a + v r = v a + v (L a r)) → ∀ (x y : X), v x = v y
```

<a id="historical-meaning"></a>

## Proposition 4.1 — Historical meaning

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.History.from_forms : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc e : X → CfD.History.K},
  (∀ (i : I) (x : X), inc x = e x - e (back i x)) →
    ∀ {x : X} {v : CfD.History.K}, CfD.History.Before back e x v → CfD.History.Prior back inc x (e x - inc x - v)
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.History.to_forms : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc e : X → CfD.History.K} (base : I),
  (∀ (i : I) (x : X), inc x = e x - e (back i x)) →
    ∀ {x : X} {p : CfD.History.K}, CfD.History.Prior back inc x p → CfD.History.Before back e x (e x - inc x - p)
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.History.return_meaning : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc e : X → CfD.History.K} (base : I),
  (∀ (i : I) (x : X), inc x = e x - e (back i x)) →
    ∀ (x : X), CfD.History.Before back e x (e x) ↔ CfD.History.Prior back inc x (-inc x)
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.History.reads_forms_iff : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc e : X → CfD.History.K}
  (base : I),
  (∀ (i : I) (x : X), inc x = e x - e (back i x)) →
    ∀ (answer : X → Prop),
      CfD.History.ReadsForms back e base answer ↔
        ∀ (x : X) (p : CfD.History.K), inc x ≠ 0 → CfD.History.Prior back inc x p → (answer x ↔ p + inc x = 0)
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.History.recovery_from_forms : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc e : X → CfD.History.K}
  (base : I),
  (∀ (i : I) (x : X), inc x = e x - e (back i x)) →
    ((∃ answer, CfD.History.ReadsForms back e base answer) ↔ CfD.History.Recovers back inc)
```

<a id="local-certificate"></a>

## Theorem 4.2 — Exact certificate

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.History.reflect_closed : ∀ {X : Type u_1} [Finite X] (f : X → X),
  Function.Bijective f → ∀ (P : X → Prop), (∀ (x : X), P (f x) → P x) → ∀ (x : X), P x → P (f x)
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.History.unique_of_recovers : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc : X → CfD.History.K}
  [Finite X], (∀ (i : I), Function.Bijective (back i)) → CfD.History.Recovers back inc → CfD.History.UniquePast back inc
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.History.certificate_of_unique : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc : X → CfD.History.K}
  [Finite X],
  (∀ (i : I), Function.Bijective (back i)) → CfD.History.UniquePast back inc → ∃ d, CfD.History.Consistent back inc d
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.History.certified : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc d : X → CfD.History.K},
  CfD.History.Consistent back inc d → ∀ {x : X} {p : CfD.History.K}, CfD.History.Prior back inc x p → d x = p
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.History.recovers_of_consistent : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc d : X → CfD.History.K},
  CfD.History.Consistent back inc d → CfD.History.Recovers back inc
```

[CfD.History.lean](../lean/CfD/History.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.History.decoder_iff : ∀ {X : Type u_1} {I : Type u_2} {back : I → X → X} {inc : X → CfD.History.K} [Finite X],
  (∀ (i : I), Function.Bijective (back i)) → (CfD.History.Recovers back inc ↔ ∃ d, CfD.History.Consistent back inc d)
```

<a id="infinite-counterexample"></a>

## Example 4.3 — Why finiteness matters

[CfD.InfiniteHistory.lean](../lean/CfD/InfiniteHistory.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.InfiniteHistory.bijective : ∀ (i : Bool), Function.Bijective (CfD.InfiniteHistory.back i)
```

[CfD.InfiniteHistory.lean](../lean/CfD/InfiniteHistory.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.InfiniteHistory.calibrated : ∀ (i : Bool) (x : CfD.InfiniteHistory.X),
  CfD.InfiniteHistory.delta x = CfD.InfiniteHistory.form x - CfD.InfiniteHistory.form (CfD.InfiniteHistory.back i x)
```

[CfD.InfiniteHistory.lean](../lean/CfD/InfiniteHistory.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.InfiniteHistory.earlier : ∀ (x : CfD.InfiniteHistory.X) (i : Bool),
  CfD.InfiniteHistory.delta x ≠ 0 →
    CfD.InfiniteHistory.delta (CfD.InfiniteHistory.back i x) = CfD.InfiniteHistory.delta x
```

[CfD.InfiniteHistory.lean](../lean/CfD/InfiniteHistory.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.InfiniteHistory.no_return : ∀ (x : CfD.InfiniteHistory.X) (p : CfD.History.K),
  CfD.InfiniteHistory.delta x ≠ 0 →
    CfD.History.Prior CfD.InfiniteHistory.back CfD.InfiniteHistory.delta x p → ¬p + CfD.InfiniteHistory.delta x = 0
```

[CfD.InfiniteHistory.lean](../lean/CfD/InfiniteHistory.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.InfiniteHistory.obstruction : CfD.History.Recovers CfD.InfiniteHistory.back CfD.InfiniteHistory.delta ∧
  ¬∃ d, CfD.History.Consistent CfD.InfiniteHistory.back CfD.InfiniteHistory.delta d
```

<a id="stopping-bound"></a>

## Lemma 5.1 — Stopping bound

[CfD.Dimension.lean](../lean/CfD/Dimension.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Dimension.quiet_mem : ∀ {V : Type u_1} [inst : AddCommGroup V] [inst_1 : Module CfD.History.K V]
  (B : V →ₗ[CfD.History.K] V) (L : V →ₗ[CfD.History.K] CfD.History.K) (x : V) (n : ℕ),
  x ∈ CfD.Dimension.quietSpace B L n ↔ CfD.Switching.Quiet (⇑B) (⇑L) n x
```

[CfD.Dimension.lean](../lean/CfD/Dimension.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Dimension.bound : ∀ {V : Type u_1} [inst : AddCommGroup V] [inst_1 : Module CfD.History.K V]
  (B : V →ₗ[CfD.History.K] V) (L : V →ₗ[CfD.History.K] CfD.History.K) [FiniteDimensional CfD.History.K V],
  ∃ r ≤ Module.finrank CfD.History.K V, CfD.Switching.Stops (⇑B) (⇑L) r
```

<a id="ordered-switching"></a>

## Theorem 5.2 — Ordered switching criterion

[CfD.Dimension.lean](../lean/CfD/Dimension.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Dimension.ordered_criterion : ∀ {V : Type u_1} [inst : AddCommGroup V] [inst_1 : Module CfD.History.K V]
  (L : V →ₗ[CfD.History.K] CfD.History.K) [FiniteDimensional CfD.History.K V] {I : Type u_2}
  (b : I → V ≃ₗ[CfD.History.K] V) (a : I),
  ∃ r ≤ Module.finrank CfD.History.K V,
    CfD.Switching.Stops (⇑(b a)) (⇑L) r ∧
      (CfD.History.Recovers (fun i => ⇑(b i)) ⇑L ↔ CfD.Switching.Test (fun i => ⇑(b i)) a (⇑L) r) ∧
        (CfD.Switching.Test (fun i => ⇑(b i)) a (⇑L) r →
          CfD.History.Consistent (fun i => ⇑(b i)) ⇑L fun x => CfD.Switching.scan (⇑(b a)) (⇑L) r ((b a) x))
```

[CfD.Switching.lean](../lean/CfD/Switching.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Switching.switching_iff : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {L : X → CfD.History.K} [inst : Add X]
  [Finite X] (a : I),
  (∀ (i : I), Function.Bijective (b i)) →
    (∀ (i : I), CfD.Switching.Additive (b i)) →
      CfD.Switching.Additive L →
        ∀ {r : ℕ}, CfD.Switching.Stops (b a) L r → (CfD.History.Recovers b L ↔ CfD.Switching.Test b a L r)
```

[CfD.Switching.lean](../lean/CfD/Switching.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Switching.scan_consistent : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {a : I} {L : X → CfD.History.K}
  {r : ℕ},
  CfD.Switching.Stops (b a) L r →
    CfD.Switching.Test b a L r → CfD.History.Consistent b L fun x => CfD.Switching.scan (b a) L r (b a x)
```

[CfD.Switching.lean](../lean/CfD/Switching.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Switching.necessary : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {L : X → CfD.History.K} [inst : Add X]
  [Finite X] (a : I),
  (∀ (i : I), Function.Bijective (b i)) →
    (∀ (i : I), CfD.Switching.Additive (b i)) →
      CfD.Switching.Additive L → CfD.History.Recovers b L → ∀ (r : ℕ), CfD.Switching.Test b a L r
```

[CfD.Switching.lean](../lean/CfD/Switching.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Switching.agree_rows : ∀ {X : Type u_1} [inst : Add X] (P : X → Prop) (f g : X → CfD.History.K),
  (∀ (x y : X), P x → P y → P (x + y)) →
    CfD.Switching.Additive f →
      CfD.Switching.Additive g →
        (∀ (z : X), P z → f z ≠ 0 → g z ≠ 0 → f z = g z) →
          ((∃ z, P z ∧ f z ≠ 0) ↔ ∃ z, P z ∧ g z ≠ 0) → ∀ (z : X), P z → f z = g z
```

[CfD.Switching.lean](../lean/CfD/Switching.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Switching.historical_criterion : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {L : X → CfD.History.K}
  [inst : Add X] [Finite X] (a : I),
  (∀ (i : I), Function.Bijective (b i)) →
    (∀ (i : I), CfD.Switching.Additive (b i)) →
      CfD.Switching.Additive L →
        ∀ {r : ℕ},
          CfD.Switching.Stops (b a) L r →
            ∀ (e : X → CfD.History.K),
              (∀ (i : I) (x : X), L x = e x - e (b i x)) →
                ((∃ answer, CfD.History.ReadsForms b e a answer) ↔ CfD.Switching.Test b a L r)
```

<a id="restricted-reader"></a>

## Corollary 5.3 — Every horizon and a restricted reader

[CfD.Switching.lean](../lean/CfD/Switching.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Switching.any_path : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {L : X → CfD.History.K} (a : I),
  (∀ (r : ℕ), CfD.Switching.Test b a L r) →
    ∀ (is : List I) (x : X), CfD.Switching.traceScan b L is x = CfD.Switching.scan (b a) L is.length (b a x)
```

[CfD.Switching.lean](../lean/CfD/Switching.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Switching.baseline_live : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {L : X → CfD.History.K} [Finite X]
  (a : I),
  Function.Bijective (b a) →
    ∀ {r : ℕ},
      CfD.Switching.Stops (b a) L r →
        ∀ (x : X), L x ≠ 0 → CfD.History.Prior b L x (CfD.Switching.scan (b a) L r (b a x))
```

[CfD.Switching.lean](../lean/CfD/Switching.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Switching.local_iff : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {L : X → CfD.History.K} [Finite X]
  {O : Type u_3} (obs : X → O) (a : I),
  Function.Bijective (b a) →
    ∀ {r : ℕ},
      CfD.Switching.Stops (b a) L r →
        CfD.Switching.Test b a L r →
          ((∃ d, ∀ (x : X) (p : CfD.History.K), L x ≠ 0 → CfD.History.Prior b L x p → (d (obs x) ↔ p + L x = 0)) ↔
            ∀ (x y : X),
              L x ≠ 0 →
                L y ≠ 0 →
                  obs x = obs y →
                    (CfD.Switching.scan (b a) L r (b a x) + L x = 0 ↔ CfD.Switching.scan (b a) L r (b a y) + L y = 0))
```

<a id="free-rows"></a>

## Lemma 5.4 — Free comparisons and the last sign

[CfD.Reduction.lean](../lean/CfD/Reduction.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Reduction.freely : ∀ {V : Type u_1} [inst : AddCommGroup V] [inst_1 : Module CfD.History.K V]
  (B : V →ₗ[CfD.History.K] V) (L : CfD.Minimum.Form V) (n : ℕ),
  (∀ j < n, ¬CfD.Switching.Stops (⇑B) (⇑L) j) → CfD.Minimum.Free (CfD.Reduction.initialRows B L n)
```

[CfD.Reduction.lean](../lean/CfD/Reduction.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Reduction.normalize : ∀ {V : Type u_1} [inst : AddCommGroup V] [inst_1 : Module CfD.History.K V]
  (B : V →ₗ[CfD.History.K] V) (L : CfD.Minimum.Form V) [FiniteDimensional CfD.History.K V],
  Function.Bijective ⇑B →
    ∀ (k : ℕ),
      CfD.Switching.Stops (⇑B) (⇑L) (k + 1) →
        (∀ j < k + 1, ¬CfD.Switching.Stops (⇑B) (⇑L) j) →
          CfD.Minimum.Free (L :: CfD.Reduction.previous B L k) ∧
            ∃ c,
              c ≠ 0 ∧
                ∀ (x : V),
                  CfD.Switching.scan (⇑B) (⇑L) (k + 1) (B x) =
                    CfD.Minimum.first (CfD.Reduction.previous B L k) x (c * L x)
```

<a id="minimum-rank"></a>

## Theorem 5.5 — Least linear information

[CfD.Minimum.lean](../lean/CfD/Minimum.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Minimum.constant_answer : ∀ {V : Type u_1} [inst : AddCommGroup V] [inst_1 : Module CfD.History.K V]
  (L : CfD.Minimum.Form V) (c : CfD.History.K) (x : V), L x ≠ 0 → (CfD.Minimum.returns L c [] x ↔ c = -1)
```

[CfD.Minimum.lean](../lean/CfD/Minimum.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Minimum.singleton : ∀ {V : Type u_1} {W : Type u_2} [inst : AddCommGroup V] [inst_1 : Module CfD.History.K V]
  [inst_2 : AddCommGroup W] [inst_3 : Module CfD.History.K W] (A : V →ₗ[CfD.History.K] W) (L : CfD.Minimum.Form V)
  (c : CfD.History.K) (g : CfD.Minimum.Form V),
  c ≠ 0 → CfD.Minimum.Free [L, g] → (CfD.Minimum.sufficient A L c [g] ↔ ∀ (z : V), A z = 0 → g z + c * L z = 0)
```

[CfD.Minimum.lean](../lean/CfD/Minimum.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Minimum.separate : ∀ (t a b : CfD.History.K),
  t ≠ 0 →
    ∃ p q,
      ∀ (r s : CfD.History.K),
        ¬(CfD.Minimum.choose p (CfD.Minimum.choose q r) = -t ↔
            CfD.Minimum.choose (p + a) (CfD.Minimum.choose (q + b) s) = -(t + t))
```

[CfD.Minimum.lean](../lean/CfD/Minimum.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Minimum.multiple : ∀ {V : Type u_1} {W : Type u_2} [inst : AddCommGroup V] [inst_1 : Module CfD.History.K V]
  [inst_2 : AddCommGroup W] [inst_3 : Module CfD.History.K W] (A : V →ₗ[CfD.History.K] W) (L : CfD.Minimum.Form V)
  (c : CfD.History.K) (g h : CfD.Minimum.Form V) (l : List (CfD.Minimum.Form V)),
  CfD.Minimum.Free (L :: g :: h :: l) →
    (CfD.Minimum.sufficient A L c (g :: h :: l) ↔ ∀ (z : V), A z = 0 → L z = 0 ∧ ∀ f ∈ g :: h :: l, f z = 0)
```

[CfD.ReturnReading.lean](../lean/CfD/ReturnReading.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.ReturnReading.three_cases : ∀ {V : Type u_1} {W : Type u_2} [inst : AddCommGroup V]
  [inst_1 : Module CfD.History.K V] [inst_2 : AddCommGroup W] [inst_3 : Module CfD.History.K W]
  (A : V →ₗ[CfD.History.K] W) (L : CfD.Minimum.Form V) (c : CfD.History.K),
  c ≠ 0 →
    ∀ (l : List (CfD.Minimum.Form V)),
      CfD.Minimum.Free (L :: l) → (CfD.Minimum.sufficient A L c l ↔ CfD.ReturnReading.needs A L c l)
```

[CfD.ReturnReading.lean](../lean/CfD/ReturnReading.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.ReturnReading.minimum_for_held_forms : ∀ {V : Type u_1} {W : Type u_2} {I : Type u_3} [inst : AddCommGroup V]
  [inst_1 : Module CfD.History.K V] [inst_2 : AddCommGroup W] [inst_3 : Module CfD.History.K W]
  [FiniteDimensional CfD.History.K V] (b : I → V ≃ₗ[CfD.History.K] V) (a : I) (L : CfD.Minimum.Form V) (k : ℕ),
  CfD.Switching.Stops (⇑(b a)) (⇑L) (k + 1) →
    (∀ j < k + 1, ¬CfD.Switching.Stops (⇑(b a)) (⇑L) j) →
      CfD.Switching.Test (fun i => ⇑(b i)) a (⇑L) (k + 1) →
        ∀ (e : V → CfD.History.K),
          (∀ (i : I) (x : V), L x = e x - e ((b i) x)) →
            ∀ (A : V →ₗ[CfD.History.K] W),
              ∃ c,
                c ≠ 0 ∧
                  (∀ (x : V),
                      CfD.Switching.scan (⇑(b a)) (⇑L) (k + 1) ((b a) x) =
                        CfD.Minimum.first (CfD.Reduction.previous (↑(b a)) L k) x (c * L x)) ∧
                    ((∃ d, CfD.History.ReadsForms (fun i => ⇑(b i)) e a fun x => d (A x)) ↔
                      CfD.ReturnReading.needs A L c (CfD.Reduction.previous (↑(b a)) L k))
```

<a id="forced-exchange"></a>

## Theorem 6.1 — Necessary and sufficient exchange

[CfD.Leaf.lean](../lean/CfD/Leaf.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Leaf.undo : ∀ (x s : CfD.Leaf.F), CfD.Leaf.hit (CfD.Leaf.hit s x) s = x
```

[CfD.Exchange.lean](../lean/CfD/Exchange.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Exchange.calibrated : ∀ {X : Type u_1} {I : Type u_2} {step : I → Equiv.Perm (CfD.Leaf.F × X)}
  {v w : X → CfD.Leaf.F} {r s : I → X → CfD.Leaf.F},
  CfD.Exchange.Law step v w r s →
    ∀ (i : I) (x : CfD.Leaf.F × X), CfD.Exchange.delta v x = x.1 - (CfD.Exchange.previous step i x).1
```

[CfD.Exchange.lean](../lean/CfD/Exchange.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Exchange.regular : ∀ {X : Type u_1} {I : Type u_2} {step : I → Equiv.Perm (CfD.Leaf.F × X)} {v w : X → CfD.Leaf.F}
  {r s : I → X → CfD.Leaf.F},
  CfD.Exchange.Law step v w r s →
    CfD.Exchange.Reliable step v w → ∀ (i : I) (z : X), CfD.Leaf.twice (v z) (r i z) (s i z)
```

[CfD.Leaf.lean](../lean/CfD/Leaf.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Leaf.copies : ∀ (v r s : CfD.Leaf.F), CfD.Leaf.twice v r s → s = v
```

[CfD.Leaf.lean](../lean/CfD/Leaf.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Leaf.cover : ∀ {X : Type u_1} [inst : Add X] (f g h : X → CfD.Leaf.F),
  CfD.Leaf.AdditiveForm f →
    CfD.Leaf.AdditiveForm g →
      CfD.Leaf.AdditiveForm h →
        ∀ (a b : X), f a ≠ 0 → g b ≠ 0 → (∀ (x : X), f x = 0 ∨ g x = 0 ∨ h x = 0) → ∀ (x : X), h x = 0
```

[CfD.Exchange.lean](../lean/CfD/Exchange.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Exchange.forced_exchange : ∀ {X : Type u_1} {I : Type u_2} {step : I → Equiv.Perm (CfD.Leaf.F × X)}
  {v w : X → CfD.Leaf.F} {r s : I → X → CfD.Leaf.F} [inst : Add X],
  CfD.Exchange.Law step v w r s →
    CfD.Exchange.Reliable step v w →
      CfD.Leaf.AdditiveForm v →
        CfD.Leaf.AdditiveForm w →
          (∀ (i : I), CfD.Leaf.AdditiveForm (r i)) → ∀ (z₀ : X), v z₀ ≠ w z₀ → CfD.Exchange.Swaps v w r s
```

[CfD.Exchange.lean](../lean/CfD/Exchange.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Exchange.exchange_suffices : ∀ {X : Type u_1} {I : Type u_2} {step : I → Equiv.Perm (CfD.Leaf.F × X)}
  {v w : X → CfD.Leaf.F} {r s : I → X → CfD.Leaf.F},
  CfD.Exchange.Law step v w r s → CfD.Exchange.Swaps v w r s → CfD.Exchange.Reliable step v w
```

[CfD.Exchange.lean](../lean/CfD/Exchange.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Exchange.reliability_iff : ∀ {X : Type u_1} {I : Type u_2} {step : I → Equiv.Perm (CfD.Leaf.F × X)}
  {v w : X → CfD.Leaf.F} {r s : I → X → CfD.Leaf.F} [inst : Add X],
  CfD.Exchange.Law step v w r s →
    CfD.Leaf.AdditiveForm v →
      CfD.Leaf.AdditiveForm w →
        (∀ (i : I), CfD.Leaf.AdditiveForm (r i)) →
          ∀ (z₀ : X), v z₀ ≠ w z₀ → (CfD.Exchange.Reliable step v w ↔ CfD.Exchange.Swaps v w r s)
```

[CfD.Exchange.lean](../lean/CfD/Exchange.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Exchange.historical_exchange : ∀ {X : Type u_1} {I : Type u_2} {step : I → Equiv.Perm (CfD.Leaf.F × X)}
  {v w : X → CfD.Leaf.F} {r s : I → X → CfD.Leaf.F} [inst : Add X] (base : I),
  CfD.Exchange.Law step v w r s →
    CfD.Leaf.AdditiveForm v →
      CfD.Leaf.AdditiveForm w →
        (∀ (i : I), CfD.Leaf.AdditiveForm (r i)) →
          ∀ (z₀ : X),
            v z₀ ≠ w z₀ →
              ((CfD.History.ReadsForms (CfD.Exchange.previous step) Prod.fst base fun x => x.1 = w x.2) ↔
                CfD.Exchange.Swaps v w r s)
```

<a id="nonadditive-example"></a>

## Example 6.2 — Reliable comparison without additivity

[CfD.Nonadditive.lean](../lean/CfD/Nonadditive.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Nonadditive.law : CfD.Exchange.Law CfD.Nonadditive.f CfD.Nonadditive.v CfD.Nonadditive.w CfD.Nonadditive.r
  CfD.Nonadditive.s
```

[CfD.Nonadditive.lean](../lean/CfD/Nonadditive.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Nonadditive.cert : CfD.History.Consistent (CfD.Exchange.previous CfD.Nonadditive.f)
  (CfD.Exchange.delta CfD.Nonadditive.v) CfD.Nonadditive.d
```

[CfD.Nonadditive.lean](../lean/CfD/Nonadditive.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Nonadditive.reliable : CfD.Exchange.Reliable CfD.Nonadditive.f CfD.Nonadditive.v CfD.Nonadditive.w
```

[CfD.Nonadditive.lean](../lean/CfD/Nonadditive.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Nonadditive.counterexample : CfD.Exchange.Law CfD.Nonadditive.f CfD.Nonadditive.v CfD.Nonadditive.w
    CfD.Nonadditive.r CfD.Nonadditive.s ∧
  CfD.Leaf.AdditiveForm CfD.Nonadditive.v ∧
    CfD.Leaf.AdditiveForm CfD.Nonadditive.w ∧
      (∃ z, CfD.Nonadditive.v z ≠ CfD.Nonadditive.w z) ∧
        ¬CfD.Leaf.AdditiveForm (CfD.Nonadditive.r ()) ∧
          (CfD.History.ReadsForms (CfD.Exchange.previous CfD.Nonadditive.f) Prod.fst () fun x =>
              x.1 = CfD.Nonadditive.w x.2) ∧
            ¬CfD.Exchange.Swaps CfD.Nonadditive.v CfD.Nonadditive.w CfD.Nonadditive.r CfD.Nonadditive.s
```

<a id="least-roles"></a>

## Theorem 6.3 — Least sufficient roles

[CfD.Support.lean](../lean/CfD/Support.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Support.expand : ∀ {R : Type u_1} [inst : DecidableEq R] [inst_1 : Fintype R] (f : CfD.Support.Row R)
  (x : R → CfD.History.K), f x = ∑ i, x i * CfD.Support.coefficient f i
```

[CfD.Support.lean](../lean/CfD/Support.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Support.hidden : ∀ {R : Type u_1} (x z : R → CfD.History.K) (l : List (CfD.Support.Row R)),
  (∀ (s t : CfD.History.K), CfD.Support.record l (x + s • z) = CfD.Support.record l (x + t • z)) → ∀ f ∈ l, f z = 0
```

[CfD.Support.lean](../lean/CfD/Support.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Support.least : ∀ {R : Type u_1} {I : Type u_2} [inst : DecidableEq R] [Fintype R]
  (rows : I → List (CfD.Support.Row R)) {e a : R},
  e ≠ a → ∀ (S : Set R), e ∈ S → a ∈ S → (CfD.Support.enough rows e a S ↔ ∀ (i : R), CfD.Support.uses rows i → i ∈ S)
```

[CfD.Support.lean](../lean/CfD/Support.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Support.determined : ∀ {R : Type u_1} {I : Type u_2} [DecidableEq R] [Fintype R]
  (rows : I → List (CfD.Support.Row R)) {e a : R},
  e ≠ a →
    ∀ (S : Set R),
      e ∈ S →
        a ∈ S →
          CfD.Support.enough rows e a S →
            ∀ (x y : R → CfD.History.K), (∀ j ∈ S, x j = y j) → ∀ (w : I), ∀ f ∈ rows w, f x = f y
```

[CfD.Support.lean](../lean/CfD/Support.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Support.erasure : ∀ {R : Type u_1} {I : Type u_2} [DecidableEq R] [Fintype R] (rows : I → List (CfD.Support.Row R))
  {e a : R},
  e ≠ a →
    ∀ (S : Set R),
      e ∈ S →
        a ∈ S →
          (CfD.Support.enough rows e a S ↔
            ∀ (x y : R → CfD.History.K),
              x e ≠ x a →
                (∀ j ∈ S, x j = y j) → ∀ (w : I), List.map (fun f => f x) (rows w) = List.map (fun f => f y) (rows w))
```

<a id="triple-laws"></a>

## Theorem 6.4 — Six autonomous triple laws

[CfD.Closure.lean](../lean/CfD/Closure.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Closure.table : ∀ (a b c d : CfD.ThreeResponses.F),
  a + b = 1 →
    c + d = 1 →
      (a, b) ≠ (c, d) →
        ∃ m, ∀ (v w : CfD.ThreeResponses.F), (a * v + b * w, c * v + d * w) = CfD.ThreeResponses.pair m v w
```

[CfD.Closure.lean](../lean/CfD/Closure.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Closure.six : ∀ {I : Type u_1} {H : Type u_2} [inst : Zero H] (r s : CfD.Closure.Output I H)
  (rest : I → CfD.ThreeResponses.F → CfD.ThreeResponses.F → CfD.ThreeResponses.F → H → H),
  CfD.Closure.LinearPart r →
    CfD.Closure.LinearPart s →
      (∀ (i : I), ∃ v w h, r i v w h ≠ s i v w h) →
        (∃ i v w h, r i v w h ≠ v) →
          (∀ (i : I) (v w : CfD.ThreeResponses.F) (h : H), r i v w h = r i v w 0) →
            (∀ (i j : I) (u v w : CfD.ThreeResponses.F) (h : H),
                r j u (s i v w h) (rest i u v w h) = r j u (s i v w 0) (rest i u v w 0)) →
              ∀ (i : I),
                ∃ m, ∀ (v w : CfD.ThreeResponses.F) (h : H), (r i v w h, s i v w h) = CfD.ThreeResponses.pair m v w
```

[CfD.Closure.lean](../lean/CfD/Closure.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Closure.from_records : ∀ {I : Type u_1} {H : Type u_2} [inst : Zero H] {R : Type u_3} [Fintype R] [DecidableEq R]
  (e a b : R),
  e ≠ a →
    ∀ (encode : CfD.ThreeResponses.F → CfD.ThreeResponses.F → CfD.ThreeResponses.F → H → R → CfD.ThreeResponses.F),
      (∀ (u v w : CfD.ThreeResponses.F) (h : H), encode u v w h e = u ∧ encode u v w h a = v ∧ encode u v w h b = w) →
        ∀ (r s : CfD.Closure.Output I H)
          (rest : I → CfD.ThreeResponses.F → CfD.ThreeResponses.F → CfD.ThreeResponses.F → H → H),
          CfD.Closure.LinearPart r →
            CfD.Closure.LinearPart s →
              (∀ (i : I), ∃ v w h, r i v w h ≠ s i v w h) →
                (∃ i v w h, r i v w h ≠ v) →
                  ∀ (rows : List I → List (CfD.Support.Row R)),
                    (∀ (i : I),
                        ∃ f ∈ rows [i], ∀ (u v w : CfD.ThreeResponses.F) (h : H), f (encode u v w h) = u - r i v w h) →
                      (∀ (i j : I),
                          ∃ f ∈ rows [i, j],
                            ∀ (u v w : CfD.ThreeResponses.F) (h : H),
                              f (encode u v w h) = -u - r i v w h - r j u (s i v w h) (rest i u v w h)) →
                        CfD.Support.enough rows e a {e, a, b} →
                          ∀ (i : I),
                            ∃ m,
                              ∀ (v w : CfD.ThreeResponses.F) (h : H),
                                (r i v w h, s i v w h) = CfD.ThreeResponses.pair m v w
```

[CfD.Closure.lean](../lean/CfD/Closure.lean) · Logical axioms used — Quot.sound, propext

```lean
@CfD.Closure.autonomous : ∀ {I : Type u_1} {Y : Type u_2} (project : Y → CfD.ThreeResponses.X) (step : I → Y → Y)
  (law : I → CfD.ThreeResponses.Rule),
  (∀ (i : I) (x : Y), project (step i x) = CfD.ThreeResponses.one (law i) (project x)) →
    ∀ (is : List I) (x y : Y),
      project x = project y →
        project (List.foldl (fun z i => step i z) x is) = project (List.foldl (fun z i => step i z) y is)
```

<a id="change-record"></a>

## Proposition 6.5 — What the receiver record misses

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.no_second_silence : ∀ (m : CfD.ThreeResponses.Rule) (x : CfD.ThreeResponses.X),
  CfD.ThreeResponses.live x = true →
    CfD.ThreeResponses.live (CfD.ThreeResponses.event m x) = true ∧ (CfD.ThreeResponses.event m x).2.1 = x.1
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.actual_answer : ∀ (m : CfD.ThreeResponses.Rule) (x : CfD.ThreeResponses.X),
  CfD.ThreeResponses.live x = true →
    CfD.ThreeResponses.answer m (CfD.ThreeResponses.event m x) = CfD.ThreeResponses.bit m x
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.iso : ∀ (x : CfD.ThreeResponses.X),
  CfD.ThreeResponses.frame (CfD.ThreeResponses.unframe x) = x ∧
    CfD.ThreeResponses.unframe (CfD.ThreeResponses.frame x) = x
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.conjugate : ∀ (x : CfD.ThreeResponses.X),
  CfD.ThreeResponses.live x = true →
    CfD.ThreeResponses.frame (CfD.ThreeResponses.event CfD.ThreeResponses.Rule.wv x) =
        CfD.ThreeResponses.event CfD.ThreeResponses.Rule.zw (CfD.ThreeResponses.frame x) ∧
      CfD.ThreeResponses.answer CfD.ThreeResponses.Rule.wv x =
        CfD.ThreeResponses.answer CfD.ThreeResponses.Rule.zw (CfD.ThreeResponses.frame x)
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.same_future : ∀ (n : ℕ) (x : CfD.ThreeResponses.X),
  CfD.ThreeResponses.live x = true →
    CfD.ThreeResponses.frame ((CfD.ThreeResponses.event CfD.ThreeResponses.Rule.wv)^[n] x) =
        (CfD.ThreeResponses.event CfD.ThreeResponses.Rule.zw)^[n] (CfD.ThreeResponses.frame x) ∧
      CfD.ThreeResponses.live ((CfD.ThreeResponses.event CfD.ThreeResponses.Rule.wv)^[n] x) = true
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.silent_equivalence : ∀ (x : CfD.ThreeResponses.X),
  CfD.ThreeResponses.live x = true →
    CfD.ThreeResponses.event CfD.ThreeResponses.Rule.wz x = CfD.ThreeResponses.event CfD.ThreeResponses.Rule.zv x
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.ThreeResponses.switching : CfD.ThreeResponses.one CfD.ThreeResponses.Rule.wz (1, 2, 1) = (1, 1, 0) ∧
  CfD.ThreeResponses.one CfD.ThreeResponses.Rule.zv (1, 0, 2) = (1, 1, 0) ∧
    CfD.ThreeResponses.one CfD.ThreeResponses.Rule.zv (1, 1, 0) = (0, 1, 1) ∧
      CfD.ThreeResponses.one CfD.ThreeResponses.Rule.wz (1, 1, 0) = (2, 1, 2)
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.onto_live : ∀ (m : CfD.ThreeResponses.Rule) (y : CfD.ThreeResponses.X),
  CfD.ThreeResponses.live y = true → ∃ x, CfD.ThreeResponses.live x = true ∧ CfD.ThreeResponses.event m x = y
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.preceding_change : ∀ (m : CfD.ThreeResponses.Rule) (y : CfD.ThreeResponses.X),
  CfD.ThreeResponses.live y = true →
    (∃ x, CfD.ThreeResponses.live x = true ∧ CfD.ThreeResponses.event m x = y) ∧
      ∀ (x : CfD.ThreeResponses.X),
        CfD.ThreeResponses.live x = true →
          CfD.ThreeResponses.event m x = y → (CfD.ThreeResponses.answer m y = true ↔ y.1 = x.2.1)
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.ThreeResponses.different_attempt : have x := CfD.ThreeResponses.rep 0;
CfD.ThreeResponses.live x = true ∧
  (CfD.ThreeResponses.one CfD.ThreeResponses.Rule.wv x).1 = 0 ∧
    (CfD.ThreeResponses.one CfD.ThreeResponses.Rule.zw (CfD.ThreeResponses.frame x)).1 = 2 ∧
      (CfD.ThreeResponses.event CfD.ThreeResponses.Rule.wv x).1 = 2 ∧
        (CfD.ThreeResponses.event CfD.ThreeResponses.Rule.zw (CfD.ThreeResponses.frame x)).1 = 2
```

<a id="participation"></a>

## Corollary 6.6 — Two additional participation tests

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.turnover : ∀ (m : CfD.ThreeResponses.Rule),
  CfD.ThreeResponses.changes m ↔
    m = CfD.ThreeResponses.Rule.vw ∨ m = CfD.ThreeResponses.Rule.wv ∨ m = CfD.ThreeResponses.Rule.zw
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.participation : ∀ (m : CfD.ThreeResponses.Rule),
  CfD.ThreeResponses.moves m ↔
    m = CfD.ThreeResponses.Rule.vz ∨
      m = CfD.ThreeResponses.Rule.wv ∨ m = CfD.ThreeResponses.Rule.wz ∨ m = CfD.ThreeResponses.Rule.zv
```

[CfD.ThreeResponses.lean](../lean/CfD/ThreeResponses.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ThreeResponses.only_exchange : ∀ (m : CfD.ThreeResponses.Rule),
  CfD.ThreeResponses.changes m ∧ CfD.ThreeResponses.moves m ↔ m = CfD.ThreeResponses.Rule.wv
```

<a id="renewed-comparison"></a>

## Corollary 6.7 — Renewal of the comparison

[CfD.Presentation.lean](../lean/CfD/Presentation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Presentation.same_turn : ∀ (t : CfD.History.K × CfD.History.K × CfD.History.K),
  CfD.Network.turn t = CfD.Leaf.shift t
```

[CfD.Leaf.lean](../lean/CfD/Leaf.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Leaf.inverse : ∀ (x : CfD.Leaf.F × CfD.Leaf.F × CfD.Leaf.F),
  CfD.Leaf.inv (CfD.Leaf.shift x) = x ∧ CfD.Leaf.shift (CfD.Leaf.inv x) = x
```

[CfD.Leaf.lean](../lean/CfD/Leaf.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Leaf.next_silent : ∀ (u w : CfD.Leaf.F), CfD.Leaf.hit w u = u ↔ u = w
```

[CfD.Leaf.lean](../lean/CfD/Leaf.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Leaf.difference_update : ∀ (u v w : CfD.Leaf.F), CfD.Leaf.hit w u - u = u - v + (v - w)
```

<a id="two-reductions"></a>

## Proposition 7.1 — Two reductions

[CfD.Presentation.lean](../lean/CfD/Presentation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Presentation.short_table : ∀ (i : CfD.Selection.Index),
  List.map CfD.Network.endpoints (CfD.Selection.circuit i) = CfD.Presentation.printed (CfD.Presentation.shortCode i)
```

[CfD.Network.lean](../lean/CfD/Network.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.involution : ∀ (x : CfD.Network.X) (h : CfD.Network.Edge), CfD.Network.hit (CfD.Network.hit x h) h = x
```

[CfD.Network.lean](../lean/CfD/Network.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.reverse_run : ∀ (x : CfD.Network.X) (g : List CfD.Network.Edge),
  CfD.Network.run (CfD.Network.run x g) g.reverse = x
```

[CfD.Selection.lean](../lean/CfD/Selection.lean) · Logical axioms used — propext

```lean
CfD.Selection.counts : ∀ (i : CfD.Selection.Index) (e : CfD.Network.Edge),
  List.count e (CfD.Selection.circuit i) =
    List.count e
      [CfD.Network.Edge.ea, CfD.Network.Edge.ae, CfD.Network.Edge.ab, CfD.Network.Edge.ab, CfD.Network.Edge.ba,
        CfD.Network.Edge.bc, CfD.Network.Edge.bd, CfD.Network.Edge.cd, CfD.Network.Edge.da, CfD.Network.Edge.db]
```

[CfD.Selection.lean](../lean/CfD/Selection.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Selection.reduced : ∀ (u v w c d : CfD.History.K),
  have x := (u, v, w, c, d);
  ((CfD.Selection.go 2 x).1 = -u - v ∧ (CfD.Selection.go 2 x).2.1 = u) ∧
    CfD.Network.triple (CfD.Selection.go 3 x) = CfD.Network.turn (CfD.Network.triple x)
```

[CfD.Presentation.lean](../lean/CfD/Presentation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Presentation.fourth_law : CfD.Exchange.Law CfD.Presentation.fourth CfD.Presentation.partner CfD.Presentation.witness
  (fun x => CfD.Presentation.witness) fun x => CfD.Presentation.partner
```

[CfD.Presentation.lean](../lean/CfD/Presentation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Presentation.fourth_reliable : CfD.Exchange.Reliable CfD.Presentation.fourth CfD.Presentation.partner
  CfD.Presentation.witness
```

<a id="order-selection"></a>

## Theorem 7.2 — Selection within the catalogue

[CfD.Selection.lean](../lean/CfD/Selection.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.Selection.witnesses : ∀ (i : CfD.Selection.Index) (k : CfD.Selection.Extra),
  i ≠ 2 →
    ¬(i = 3 ∧ k = 0) →
      have y := CfD.Selection.probe i k;
      CfD.Selection.extra k CfD.Network.origin = CfD.Selection.extra k y ∧
        ((CfD.Selection.act CfD.Network.origin [i]).1 ≠ (CfD.Selection.act y [i]).1 ∨
          (CfD.Selection.act CfD.Network.origin [i, i]).1 ≠ (CfD.Selection.act y [i, i]).1)
```

[CfD.Selection.lean](../lean/CfD/Selection.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Selection.only_third : ∀ (is : List CfD.Selection.Index),
  (∀ i ∈ is, i = 2) →
    ∀ (x y : CfD.Network.X), x.1 = y.1 → x.2.1 = y.2.1 → (CfD.Selection.act x is).1 = (CfD.Selection.act y is).1
```

[CfD.Selection.lean](../lean/CfD/Selection.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Selection.only_fourth : ∀ (is : List CfD.Selection.Index),
  (∀ i ∈ is, i = 3) →
    ∀ (x y : CfD.Network.X),
      CfD.Network.triple x = CfD.Network.triple y →
        CfD.Network.triple (CfD.Selection.act x is) = CfD.Network.triple (CfD.Selection.act y is)
```

[CfD.Selection.lean](../lean/CfD/Selection.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Selection.selected : ∀ (M : CfD.Selection.Index → Prop) (k : CfD.Selection.Extra),
  CfD.Selection.Varies M ∧ CfD.Selection.Enough M k ↔ (∀ (i : CfD.Selection.Index), M i ↔ i = 3) ∧ k = 0
```

<a id="circulation"></a>

## Proposition 7.3 — Least counts and larger alternatives

[CfD.Circulation.lean](../lean/CfD/Circulation.lean) · Logical axioms used — propext

```lean
CfD.Circulation.attained : CfD.Circulation.balanced CfD.Circulation.lower ∧
  ∀ (i : CfD.Selection.Index) (e : CfD.Network.Edge), List.count e (CfD.Selection.circuit i) = CfD.Circulation.lower e
```

[CfD.Circulation.lean](../lean/CfD/Circulation.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.Circulation.least : ∀ (n : CfD.Network.Edge → ℕ),
  (∀ (e : CfD.Network.Edge), 0 < n e) →
    CfD.Circulation.balanced n → ∀ (e : CfD.Network.Edge), CfD.Circulation.lower e ≤ n e
```

[CfD.Circulation.lean](../lean/CfD/Circulation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Circulation.words : ∀ (i : Fin 8),
  List.map CfD.Network.endpoints (CfD.Circulation.exampleWord i) = CfD.Presentation.printed (CfD.Circulation.code i)
```

[CfD.Circulation.lean](../lean/CfD/Circulation.lean) · Logical axioms used — propext

```lean
CfD.Circulation.covered : ∀ (e : CfD.Network.Edge) (i : Fin 8), 0 < List.count e (CfD.Circulation.exampleWord i)
```

[CfD.Circulation.lean](../lean/CfD/Circulation.lean) · Logical axioms used — propext

```lean
CfD.Circulation.matched : ∀ (e : CfD.Network.Edge),
  List.count e (CfD.Circulation.exampleWord 6) = List.count e (CfD.Circulation.exampleWord 7) ∧
    List.count e (CfD.Circulation.exampleWord 7) =
      if e = CfD.Network.Edge.ab then 4 else if e = CfD.Network.Edge.ba then 3 else 1
```

[CfD.Circulation.lean](../lean/CfD/Circulation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Circulation.realize : ∀ (i : Fin 8) (x : CfD.Network.X),
  CfD.Network.triple (CfD.Network.run x (CfD.Circulation.exampleWord i)) =
    CfD.ThreeResponses.one (CfD.Circulation.rule i) (CfD.Network.triple x)
```

<a id="reset"></a>

## Proposition 7.4 — A participant can reset

[CfD.Renewal.lean](../lean/CfD/Renewal.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Renewal.lap : ∀ (u v w c d : CfD.History.K), CfD.Selection.go 3 (u, v, w, c, d) = CfD.Renewal.step (u, v, w, c, d)
```

[CfD.Renewal.lean](../lean/CfD/Renewal.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Renewal.transfer : ∀ (u v w c d : CfD.History.K),
  have x := (u, v, w, c, d);
  CfD.Renewal.charge (CfD.Renewal.step x) = CfD.Renewal.charge x ∧
    CfD.Renewal.offset (CfD.Renewal.step x) = -CfD.Renewal.offset x ∧
      CfD.Renewal.last (CfD.Renewal.step x) = CfD.Renewal.last x - CfD.Renewal.offset x ∧
        CfD.Renewal.left (CfD.Renewal.step x) = CfD.Renewal.right x ∧
          CfD.Renewal.right (CfD.Renewal.step x) = CfD.Renewal.left x + CfD.Renewal.gap x ∧
            CfD.Renewal.right x = CfD.Renewal.gap x + CfD.Renewal.offset x - CfD.Renewal.charge x
```

[CfD.Renewal.lean](../lean/CfD/Renewal.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Renewal.exact : ∀ (x : CfD.Network.X),
  CfD.Renewal.renews x ∧ CfD.Renewal.renews (CfD.Renewal.step x) ↔ CfD.Renewal.restricted x
```

[CfD.Renewal.lean](../lean/CfD/Renewal.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Renewal.invariant : ∀ (x : CfD.Network.X), CfD.Renewal.restricted (CfD.Renewal.step x) ↔ CfD.Renewal.restricted x
```

[CfD.Renewal.lean](../lean/CfD/Renewal.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Renewal.characterization : ∀ (u v w c d : CfD.History.K), c - w = 0 ∧ u - v + w + c + d = 0 ↔ c = w ∧ d = v + w - u
```

[CfD.Renewal.lean](../lean/CfD/Renewal.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Renewal.readout : ∀ (u v w : CfD.History.K),
  have x := (u, v, w, w, v + w - u);
  CfD.Renewal.left x = CfD.Network.inc x ∧
    CfD.Renewal.right x = CfD.Renewal.gap x ∧
      CfD.Renewal.last (CfD.Renewal.step x) = CfD.Renewal.last x ∧
        (u ≠ v ∨ u ≠ w → (CfD.Renewal.right x = 0 ↔ CfD.Network.inc x ≠ 0 ∧ u = w))
```

<a id="directed-counts"></a>

## Proposition 8.1 — Identical directed counts

[CfD.Presentation.lean](../lean/CfD/Presentation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Presentation.long_table : ∀ (i : CfD.Network.Route),
  List.map CfD.Network.endpoints (CfD.Network.word i) = CfD.Presentation.printed (CfD.Presentation.longCode i)
```

[CfD.Network.lean](../lean/CfD/Network.lean) · Logical axioms used — none

```lean
CfD.Network.counts : ∀ (m : CfD.Network.Route) (e : CfD.Network.Edge),
  List.count e (CfD.Network.word m) = List.count e CfD.Network.countWord
```

[CfD.Network.lean](../lean/CfD/Network.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.inverse : ∀ (m : CfD.Network.Route) (x : CfD.Network.X),
  CfD.Network.back m (CfD.Network.next m x) = x ∧ CfD.Network.next m (CfD.Network.back m x) = x
```

[CfD.Network.lean](../lean/CfD/Network.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.cal : ∀ (m : CfD.Network.Route) (x : CfD.Network.X), CfD.Network.inc x = x.1 - (CfD.Network.back m x).1
```

[CfD.Network.lean](../lean/CfD/Network.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.Network.different_exterior : CfD.Network.next CfD.Network.Route.A CfD.Network.origin = (0, 0, 1, 2, 2) ∧
  CfD.Network.next CfD.Network.Route.B CfD.Network.origin = (0, 0, 1, 1, 0) ∧
    CfD.Network.next CfD.Network.Route.C CfD.Network.origin = (0, 0, 1, 0, 1) ∧
      CfD.Network.next CfD.Network.Route.D CfD.Network.origin = (2, 0, 0, 0, 0) ∧
        CfD.Network.next CfD.Network.Route.F CfD.Network.origin = (2, 0, 2, 0, 1) ∧
          CfD.Network.next CfD.Network.Route.G CfD.Network.origin = (1, 0, 1, 2, 1)
```

[CfD.Network.lean](../lean/CfD/Network.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.first_three : ∀ (u v w c d : CfD.History.K),
  have x := (u, v, w, c, d);
  CfD.Network.triple (CfD.Network.next CfD.Network.Route.A x) = CfD.Network.turn (CfD.Network.triple x) ∧
    CfD.Network.triple (CfD.Network.next CfD.Network.Route.B x) = CfD.Network.turn (CfD.Network.triple x) ∧
      CfD.Network.triple (CfD.Network.next CfD.Network.Route.C x) = (-u - w, u, v + c - d)
```

<a id="four-outcomes"></a>

## Theorem 8.2 — Four outcomes at one present

[CfD.Separation.lean](../lean/CfD/Separation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.certificates : CfD.History.Consistent (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B)
    CfD.Network.inc CfD.Network.holdAB ∧
  CfD.History.Consistent (CfD.Network.priorMap CfD.Network.Route.F CfD.Network.Route.G) CfD.Network.inc
    CfD.Network.holdFG
```

[CfD.Separation.lean](../lean/CfD/Separation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.recoverable : CfD.History.Recovers (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B)
    CfD.Network.inc ∧
  CfD.History.Recovers (CfD.Network.priorMap CfD.Network.Route.F CfD.Network.Route.G) CfD.Network.inc
```

[CfD.Separation.lean](../lean/CfD/Separation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.origin_returns : CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B)
    CfD.Network.inc CfD.Network.origin 1 ∧
  CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.F CfD.Network.Route.G) CfD.Network.inc CfD.Network.origin
      1 ∧
    (∀ (p : CfD.History.K),
        CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.B) CfD.Network.inc
            CfD.Network.origin p →
          p + CfD.Network.inc CfD.Network.origin = 0) ∧
      ∀ (p : CfD.History.K),
        CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.F CfD.Network.Route.G) CfD.Network.inc
            CfD.Network.origin p →
          p + CfD.Network.inc CfD.Network.origin = 0
```

[CfD.Separation.lean](../lean/CfD/Separation.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.Network.conflicting_AC : CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.C)
    CfD.Network.inc CfD.Network.origin 1 ∧
  CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.A CfD.Network.Route.C) CfD.Network.inc CfD.Network.origin 2
```

[CfD.Separation.lean](../lean/CfD/Separation.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.Network.conflicting_GD : CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.G CfD.Network.Route.D)
    CfD.Network.inc CfD.Network.origin 1 ∧
  CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.G CfD.Network.Route.D) CfD.Network.inc CfD.Network.origin 2
```

[CfD.Separation.lean](../lean/CfD/Separation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.four_cases : (CfD.Network.certain CfD.Network.Route.A CfD.Network.Route.B CfD.Network.origin ∧
    CfD.Network.commonNext CfD.Network.Route.A CfD.Network.Route.B CfD.Network.origin) ∧
  (CfD.Network.certain CfD.Network.Route.F CfD.Network.Route.G CfD.Network.origin ∧
      ¬CfD.Network.commonNext CfD.Network.Route.F CfD.Network.Route.G CfD.Network.origin) ∧
    (¬CfD.Network.certain CfD.Network.Route.A CfD.Network.Route.C CfD.Network.origin ∧
        CfD.Network.commonNext CfD.Network.Route.A CfD.Network.Route.C CfD.Network.origin) ∧
      ¬CfD.Network.certain CfD.Network.Route.G CfD.Network.Route.D CfD.Network.origin ∧
        ¬CfD.Network.commonNext CfD.Network.Route.G CfD.Network.Route.D CfD.Network.origin
```

[CfD.Separation.lean](../lean/CfD/Separation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.all_AB : ∀ (is : List Bool) (x : CfD.Network.X),
  CfD.Network.triple (CfD.Network.iterateAB is x) = CfD.Network.turn^[is.length] (CfD.Network.triple x)
```

[CfD.Separation.lean](../lean/CfD/Separation.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.Network.all_AC : ∀ (x : CfD.Network.X), CfD.Network.commonNext CfD.Network.Route.A CfD.Network.Route.C x
```

[CfD.Presentation.lean](../lean/CfD/Presentation.lean) · Logical axioms used — Quot.sound, propext

```lean
CfD.Presentation.next_returns : CfD.Network.inc CfD.Network.origin = 2 ∧
  CfD.Network.inc (CfD.Network.next CfD.Network.Route.F CfD.Network.origin) = 2 ∧
    CfD.Network.inc (CfD.Network.next CfD.Network.Route.G CfD.Network.origin) = 1 ∧
      CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.F CfD.Network.Route.G) CfD.Network.inc
          (CfD.Network.next CfD.Network.Route.F CfD.Network.origin) (CfD.Network.inc CfD.Network.origin) ∧
        CfD.History.Prior (CfD.Network.priorMap CfD.Network.Route.F CfD.Network.Route.G) CfD.Network.inc
            (CfD.Network.next CfD.Network.Route.G CfD.Network.origin) (CfD.Network.inc CfD.Network.origin) ∧
          CfD.Network.inc CfD.Network.origin +
                CfD.Network.inc (CfD.Network.next CfD.Network.Route.F CfD.Network.origin) ≠
              0 ∧
            CfD.Network.inc CfD.Network.origin +
                CfD.Network.inc (CfD.Network.next CfD.Network.Route.G CfD.Network.origin) =
              0
```

<a id="reading-costs"></a>

## Proposition 8.3 — Two costs of reading a return

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.ab : ∀ (u v w c d : CfD.History.K),
  have x := (u, v, w, c, d);
  CfD.Network.inc (CfD.Network.back CfD.Network.Route.A x) = CfD.ReadingCosts.a1 x ∧
    CfD.ReadingCosts.a1 (CfD.Network.back CfD.Network.Route.A x) = CfD.Network.inc x - CfD.ReadingCosts.a1 x ∧
      CfD.Network.inc (CfD.Network.back CfD.Network.Route.B x) = CfD.ReadingCosts.a1 x ∧
        CfD.ReadingCosts.a1 (CfD.Network.back CfD.Network.Route.B x) = CfD.Network.inc x - CfD.ReadingCosts.a1 x ∧
          CfD.ReadingCosts.a1 x + CfD.Network.inc x = x.1 - x.2.2.1
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.fg : ∀ (u v w c d : CfD.History.K),
  have x := (u, v, w, c, d);
  CfD.Network.inc (CfD.Network.back CfD.Network.Route.F x) = CfD.ReadingCosts.g1 x ∧
    CfD.ReadingCosts.g1 (CfD.Network.back CfD.Network.Route.F x) = CfD.ReadingCosts.g2 x ∧
      CfD.ReadingCosts.g2 (CfD.Network.back CfD.Network.Route.F x) = CfD.ReadingCosts.g3 x ∧
        CfD.ReadingCosts.g3 (CfD.Network.back CfD.Network.Route.F x) = CfD.ReadingCosts.g4 x ∧
          CfD.Network.inc (CfD.Network.back CfD.Network.Route.G x) = CfD.ReadingCosts.g1 x ∧
            CfD.ReadingCosts.g1 (CfD.Network.back CfD.Network.Route.G x) = CfD.ReadingCosts.g2 x ∧
              CfD.ReadingCosts.g2 (CfD.Network.back CfD.Network.Route.G x) =
                  CfD.ReadingCosts.g3 x + CfD.ReadingCosts.g2 x ∧
                CfD.ReadingCosts.g3 (CfD.Network.back CfD.Network.Route.G x) =
                    CfD.ReadingCosts.g4 x + CfD.ReadingCosts.g2 x ∧
                  CfD.ReadingCosts.g4 x =
                    -CfD.Network.inc x - CfD.ReadingCosts.g1 x + CfD.ReadingCosts.g2 x - CfD.ReadingCosts.g3 x
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.kernel : ∀ (u v w c d : CfD.History.K),
  have x := (u, v, w, c, d);
  CfD.Network.inc x = 0 ∧ CfD.ReadingCosts.g1 x = 0 ∧ CfD.ReadingCosts.g2 x = 0 ∧ CfD.ReadingCosts.g3 x = 0 ↔
    u = v ∧ u = w ∧ u = c ∧ u = d
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.guard_matters : CfD.Network.inc CfD.Network.origin ≠ 0 ∧
  CfD.Network.inc (CfD.Network.back CfD.Network.Route.F CfD.Network.origin) = 1 ∧
    CfD.Network.inc (CfD.Network.back CfD.Network.Route.G CfD.Network.origin) = 1 ∧
      CfD.ReadingCosts.g2 (CfD.Network.back CfD.Network.Route.F CfD.Network.origin) = 1 ∧
        CfD.ReadingCosts.g2 (CfD.Network.back CfD.Network.Route.G CfD.Network.origin) = 0
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.right_inverse : ∀ (l p q r : CfD.History.K),
  CfD.ReadingCosts.four (CfD.ReadingCosts.realise l p q r) = (l, p, q, r)
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.free_ab : CfD.Minimum.Free [CfD.ReadingCosts.liveRow, CfD.ReadingCosts.abRow]
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.free_fg : CfD.Minimum.Free
  [CfD.ReadingCosts.liveRow, CfD.ReadingCosts.firstFG, CfD.ReadingCosts.secondFG, CfD.ReadingCosts.thirdFG]
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.ReadingCosts.reads_iff : ∀ {W : Type u_1} [inst : AddCommGroup W] [inst_1 : Module CfD.History.K W]
  (m n : CfD.Network.Route) (hold : CfD.Network.X → CfD.History.K),
  CfD.History.Consistent (CfD.Network.priorMap m n) CfD.Network.inc hold →
    ∀ (obs : CfD.Network.X →ₗ[CfD.History.K] W) (c : CfD.History.K) (rows : List (CfD.Minimum.Form CfD.Network.X)),
      (∀ (x : CfD.Network.X),
          CfD.Network.inc x ≠ 0 →
            (CfD.Minimum.returns CfD.ReadingCosts.liveRow c rows x ↔ hold x + CfD.Network.inc x = 0)) →
        (CfD.ReadingCosts.Reads m n obs ↔ CfD.Minimum.sufficient obs CfD.ReadingCosts.liveRow c rows)
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.ab_test : ∀ (x : CfD.Network.X),
  CfD.Network.inc x ≠ 0 →
    (CfD.Minimum.returns CfD.ReadingCosts.liveRow 1 [CfD.ReadingCosts.abRow] x ↔
      CfD.Network.holdAB x + CfD.Network.inc x = 0)
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.fg_test : ∀ (x : CfD.Network.X),
  CfD.Network.inc x ≠ 0 →
    (CfD.Minimum.returns CfD.ReadingCosts.liveRow (-1)
        [CfD.ReadingCosts.firstFG, CfD.ReadingCosts.secondFG, CfD.ReadingCosts.thirdFG] x ↔
      CfD.Network.holdFG x + CfD.Network.inc x = 0)
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.ReadingCosts.ab_iff : ∀ {W : Type u_1} [inst : AddCommGroup W] [inst_1 : Module CfD.History.K W]
  (obs : CfD.Network.X →ₗ[CfD.History.K] W),
  CfD.ReadingCosts.Reads CfD.Network.Route.A CfD.Network.Route.B obs ↔ obs.ker ≤ LinearMap.ker CfD.ReadingCosts.one
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.ReadingCosts.fg_iff : ∀ {W : Type u_1} [inst : AddCommGroup W] [inst_1 : Module CfD.History.K W]
  (obs : CfD.Network.X →ₗ[CfD.History.K] W),
  CfD.ReadingCosts.Reads CfD.Network.Route.F CfD.Network.Route.G obs ↔ obs.ker ≤ CfD.ReadingCosts.four.ker
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.ReadingCosts.rank_bound : ∀ {W : Type u_1} [inst : AddCommGroup W] [inst_1 : Module CfD.History.K W] {Y : Type u_2}
  [inst_2 : AddCommGroup Y] [inst_3 : Module CfD.History.K Y] (obs : CfD.Network.X →ₗ[CfD.History.K] W)
  (required : CfD.Network.X →ₗ[CfD.History.K] Y),
  obs.ker ≤ required.ker → Module.finrank CfD.History.K ↥required.range ≤ Module.finrank CfD.History.K ↥obs.range
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.rank_one : Module.finrank CfD.History.K ↥(LinearMap.range CfD.ReadingCosts.one) = 1
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.rank_four : Module.finrank CfD.History.K ↥CfD.ReadingCosts.four.range = 4
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.ReadingCosts.minimum_ab : ∀ {W : Type u_1} [inst : AddCommGroup W] [inst_1 : Module CfD.History.K W]
  (obs : CfD.Network.X →ₗ[CfD.History.K] W),
  CfD.ReadingCosts.Reads CfD.Network.Route.A CfD.Network.Route.B CfD.ReadingCosts.one ∧
    Module.finrank CfD.History.K ↥(LinearMap.range CfD.ReadingCosts.one) = 1 ∧
      (CfD.ReadingCosts.Reads CfD.Network.Route.A CfD.Network.Route.B obs → 1 ≤ Module.finrank CfD.History.K ↥obs.range)
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.ReadingCosts.minimum_fg : ∀ {W : Type u_1} [inst : AddCommGroup W] [inst_1 : Module CfD.History.K W]
  (obs : CfD.Network.X →ₗ[CfD.History.K] W),
  CfD.ReadingCosts.Reads CfD.Network.Route.F CfD.Network.Route.G CfD.ReadingCosts.four ∧
    Module.finrank CfD.History.K ↥CfD.ReadingCosts.four.range = 4 ∧
      (CfD.ReadingCosts.Reads CfD.Network.Route.F CfD.Network.Route.G obs → 4 ≤ Module.finrank CfD.History.K ↥obs.range)
```

<a id="prediction-recall"></a>

## Corollary 8.4 — Prediction of every held form forces recall

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.ac_start : ∀ (i j : Bool),
  have y := CfD.Network.next (CfD.Network.pair CfD.Network.Route.A CfD.Network.Route.C i) CfD.Network.origin;
  y.1 = 0 ∧ (CfD.Network.next (CfD.Network.pair CfD.Network.Route.A CfD.Network.Route.C j) y).1 = 2
```

[CfD.ReadingCosts.lean](../lean/CfD/ReadingCosts.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
CfD.ReadingCosts.ac_third : (CfD.Network.next CfD.Network.Route.A
        (CfD.Network.next CfD.Network.Route.A (CfD.Network.next CfD.Network.Route.A CfD.Network.origin))).1 =
    1 ∧
  (CfD.Network.next CfD.Network.Route.A
        (CfD.Network.next CfD.Network.Route.C (CfD.Network.next CfD.Network.Route.C CfD.Network.origin))).1 =
    2
```

[CfD.Horizons.lean](../lean/CfD/Horizons.lean) · Logical axioms used — propext

```lean
@CfD.Horizons.same_before : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {e : X → CfD.History.K} {x y : X}
  {p q : CfD.History.K},
  CfD.History.Before b e x p →
    CfD.History.Before b e y q →
      (∀ (u v : List I), u.length = v.length → CfD.Profiles.response b e x u = CfD.Profiles.response b e y v) → p = q
```

[CfD.Horizons.lean](../lean/CfD/Horizons.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Horizons.before_exists : ∀ {X : Type u_1} {I : Type u_2} {b : I → X → X} {e : X → CfD.History.K} [Finite X]
  (a : I), Function.Bijective (b a) → ∀ (x : X), e x ≠ e (b a x) → ∃ p, CfD.History.Before b e x p
```

[CfD.Horizons.lean](../lean/CfD/Horizons.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Horizons.same_earlier : ∀ {X : Type u_1} {I : Type u_2} [Finite X] (f : I → Equiv.Perm X) (e : X → CfD.History.K)
  {x y : X} {p r : CfD.History.K},
  CfD.Horizons.Match (fun i => ⇑(f i)) (fun x => ()) e x y →
    CfD.History.Before (fun i => ⇑(Equiv.symm (f i))) e x p →
      CfD.History.Before (fun i => ⇑(Equiv.symm (f i))) e y r → p = r
```

[CfD.Horizons.lean](../lean/CfD/Horizons.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Horizons.prediction_forces_recall : ∀ {X : Type u_1} {I : Type u_2} [Finite X] (f : I → Equiv.Perm X)
  (e : X → CfD.History.K) (a : I) (x : X),
  CfD.Horizons.Match (fun i => ⇑(f i)) (fun x => ()) e x x →
    e x ≠ e ((Equiv.symm (f a)) x) → ∃! p, CfD.History.Before (fun i => ⇑(Equiv.symm (f i))) e x p
```

[CfD.Horizons.lean](../lean/CfD/Horizons.lean) · Logical axioms used — Classical.choice, Quot.sound, propext

```lean
@CfD.Horizons.report_recalls : ∀ {X : Type u_1} {I : Type u_2} {O : Type u_3} [Finite X] (f : I → Equiv.Perm X)
  (e : X → CfD.History.K) (obs : X → O) (a : I),
  CfD.Profiles.Determined (fun i => ⇑(f i)) (fun x => ()) e obs →
    ∃ d, CfD.History.ReadsForms (fun i => ⇑(Equiv.symm (f i))) e a fun x => d (obs x)
```

<a id="added-data"></a>

## Proposition A.1 — Freedom of added data

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
@CfD.Existence.excludes : ∀ {X : Type u_1} (E : X → Prop), CfD.Existence.present E → ¬CfD.Existence.emptyAt E
```

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
@CfD.Existence.empty_iff : ∀ {X : Type u_1} (E : X → Prop), CfD.Existence.emptyAt E ↔ ¬CfD.Existence.present E
```

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
@CfD.Existence.free_extension : ∀ {X : Type u_1} {D : Type u_2} (E : X → Prop),
  CfD.Existence.present E → ∀ (test : D → Prop), (∀ (d : D), CfD.Existence.present E → test d) ↔ ∀ (d : D), test d
```

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
CfD.Existence.silent_singleton : ∃ E R F,
  CfD.Existence.present E ∧ (∀ (x y : Unit), ¬R x y) ∧ (∀ (x : Unit), F x = x) ∧ ∀ (x y : Unit), x = y
```

[CfD.Unary.lean](../lean/CfD/Unary.lean) · Logical axioms used — none

```lean
@CfD.Unary.singleton_silent : ∀ {X : Type u_1} {Y : Type u_2} [Subsingleton X] (f : X → X) (r : X → Y) (x y : X)
  (i j : ℕ), r (f^[i] x) = r (f^[j] y)
```

<a id="persistence"></a>

## Proposition A.2 — Persistence and identity

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
CfD.Existence.two_slices : ∃ E, CfD.Existence.present (E false) ∧ CfD.Existence.emptyAt (E true)
```

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
CfD.Existence.no_shared_witness : ∃ E, (∀ (s : Bool), CfD.Existence.present (E s)) ∧ ¬∃ x, ∀ (s : Bool), E s x
```

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
@CfD.Existence.unrestricted : ∀ {S : Type u_1} (E : S → Prop),
  CfD.Existence.present E → ((∀ (R : S → S → Prop), CfD.Existence.closed E R) ↔ ∀ (s : S), E s)
```

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
CfD.Existence.merge : ∃ E F,
  CfD.Existence.present E ∧ (∀ (x : Bool), E x) ∧ (CfD.Existence.closed E fun x y => F x = y) ∧ ¬Function.Injective F
```

<a id="presence"></a>

## Proposition A.3 — Two limits of presence

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — Classical.choice, propext

```lean
@CfD.Existence.factor : ∀ {X : Type u_1} {O : Type u_2} (E : X → Prop) (read : X → O),
  (∃ q, ∀ (x : X), q (read x) ↔ E x) ↔ ∀ (x y : X), read x = read y → (E x ↔ E y)
```

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — none

```lean
CfD.Existence.blind : ∀ (J : Type u_1), ∃ E read, CfD.Existence.present E ∧ E true ∧ ¬E false ∧ read true = read false
```

[CfD.Existence.lean](../lean/CfD/Existence.lean) · Logical axioms used — propext

```lean
@CfD.Existence.status_additive : ∀ {A : Type u_1} [inst : AddGroup A] (f : Prop → A),
  (∀ (p q : Prop), f (p ∨ q) = f p + f q) → ∀ (p : Prop), f p = 0
```
