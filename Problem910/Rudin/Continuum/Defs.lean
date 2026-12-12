import Rudin.Interface

/-!
# Rudin's continuum `I`: definitions (§1 of the paper)

Indices start at `0` here, whereas the paper starts at `1`. So Rudin's chain `Γₙ` is `Γ (n-1)`,
and the links `L₁, …, Lₙ` of a chain are `link 0, …, link (len-1)`.

Rudin defines the ends of a section `U` through a homeomorphism of `closure U` with
`Cantor set × [0,1]` (1.4 (b)). Here the ends are defined intrinsically, as the two parts of
`closure U \ U` lying in the neighbouring links `L_{i-1}` and `L_{j+1}`. For the concrete
continuum, `Plane.section_prod` (Product.lean) gives the product structure behind Rudin's
picture: in coordinates, `U = (i, j + 1) × H`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

/-- An arc: a homeomorphic image of `[0,1]`. -/
def IsArc (A : Set E) : Prop :=
  ∃ f : unitInterval → E, Continuous f ∧ Function.Injective f ∧ range f = A

/-- An arc segment: an arc minus its end points. -/
def IsArcSegment (J : Set E) : Prop :=
  ∃ f : unitInterval → E, Continuous f ∧ Function.Injective f ∧
    J = f '' {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}

/-- A 2-cell: a homeomorphic image of a closed square. -/
def IsTwoCell (L : Set E) : Prop :=
  ∃ f : unitInterval × unitInterval → E, Continuous f ∧ Function.Injective f ∧ range f = L

/-- **Rudin 1.1.** A chain of 2-cells `link 0, …, link (len-1)`: consecutive links meet in an
arc and non-consecutive links are disjoint. -/
structure Chain (E : Type) [MetricSpace E] where
  len : ℕ
  link : ℕ → Set E
  isTwoCell : ∀ i < len, IsTwoCell (link i)
  inter_nonempty_iff :
    ∀ i < len, ∀ j < len, (link i ∩ link j).Nonempty ↔ i ≤ j + 1 ∧ j ≤ i + 1
  isArc_inter : ∀ m, m + 1 < len → IsArc (link m ∩ link (m + 1))

namespace Chain

/-- `Γ*`, the union of the links. -/
def star (Γ : Chain E) : Set E := ⋃ i, ⋃ _ : i < Γ.len, Γ.link i

/-- **Rudin 1.2.** `Γ` is of type `(x, y, z)`: each end link contains one of `x`, `z` in its
interior, and `y` is in the interior of some middle link. -/
def IsType (Γ : Chain E) (x y z : E) : Prop :=
  ((x ∈ interior (Γ.link 0) ∧ z ∈ interior (Γ.link (Γ.len - 1))) ∨
    (z ∈ interior (Γ.link 0) ∧ x ∈ interior (Γ.link (Γ.len - 1)))) ∧
  ∃ i, 0 < i ∧ i + 1 < Γ.len ∧ y ∈ interior (Γ.link i)

end Chain

/-- The cyclic pattern of types `(a,b,c), (b,c,a), (c,a,b), (a,b,c), …` of Rudin 1.2 (1). -/
def CycType (Γ : Chain E) (n : ℕ) (a b c : E) : Prop :=
  match n % 3 with
  | 0 => Γ.IsType a b c
  | 1 => Γ.IsType b c a
  | _ => Γ.IsType c a b

/-- **Rudin 1.2.** A sequence of chains with properties (1)–(5). -/
structure RudinSeq (E : Type) [MetricSpace E] where
  a : E
  b : E
  c : E
  Γ : ℕ → Chain E
  /-- (1) -/
  type : ∀ n, CycType (Γ n) n a b c
  /-- (2) -/
  nested : ∀ n, (Γ (n + 1)).star ⊆ interior (Γ n).star
  /-- (3) -/
  refines : ∀ n, ∀ i < (Γ (n + 1)).len, ∃ j < (Γ n).len, (Γ (n + 1)).link i ⊆ (Γ n).link j
  /-- (4) -/
  prop4 : ∀ n, ∀ l < (Γ n).len, a ∉ (Γ n).link l → b ∉ (Γ n).link l → c ∉ (Γ n).link l →
    ∀ i j, i < j → j < (Γ (n + 1)).len → (Γ (n + 1)).link i ⊆ (Γ n).link l →
      (Γ (n + 1)).link j ⊆ (Γ n).link l →
      (∀ k, i < k → k < j → (Γ (n + 1)).link k ⊆ interior ((Γ n).link l)) ∨
      (∃ k, i < k ∧ k < j ∧
        (a ∈ (Γ (n + 1)).link k ∨ b ∈ (Γ (n + 1)).link k ∨ c ∈ (Γ (n + 1)).link k))
  /-- (5) -/
  diam_lt : ∀ n, ∀ i < (Γ n).len, diam ((Γ n).link i) < 1 / ((n : ℝ) + 1)

namespace RudinSeq

variable (Q : RudinSeq E)

/-- Rudin's continuum `I = ⋂ₙ Γₙ*`. -/
def I : Set E := ⋂ n, (Q.Γ n).star

/-- The three special points. -/
def bad : Set E := {Q.a, Q.b, Q.c}

/-- **Rudin 1.4 (a).** A section, given with its defining data: the chain `Γ k` and the links
`i, …, j`. None of these links is an end link, and none contains `a`, `b` or `c`. -/
structure Section (Q : RudinSeq E) where
  k : ℕ
  i : ℕ
  j : ℕ
  one_le_i : 1 ≤ i
  i_le_j : i ≤ j
  j_lt : j + 1 < (Q.Γ k).len
  nobad : ∀ m, i ≤ m → m ≤ j →
    Q.a ∉ (Q.Γ k).link m ∧ Q.b ∉ (Q.Γ k).link m ∧ Q.c ∉ (Q.Γ k).link m

namespace Section

variable {Q} (U : Section Q)

/-- `L_i ∪ … ∪ L_j`. -/
def links : Set E := ⋃ m ∈ Icc U.i U.j, (Q.Γ U.k).link m

/-- The section itself, `U = I ∩ interior (L_i ∪ … ∪ L_j)`. -/
def carrier : Set E := Q.I ∩ interior U.links

/-- The end of `U` towards `L_{i-1}`. -/
def end₀ : Set E := (closure U.carrier \ U.carrier) ∩ (Q.Γ U.k).link (U.i - 1)

/-- The end of `U` towards `L_{j+1}`. -/
def end₁ : Set E := (closure U.carrier \ U.carrier) ∩ (Q.Γ U.k).link (U.j + 1)

/-- Both ends. -/
def ends : Set E := U.end₀ ∪ U.end₁

/-- **Rudin 1.4 (c).** `V` is a block of `U`. -/
def IsBlock (V U : Section Q) : Prop := V.k = U.k ∧ U.i ≤ V.i ∧ V.j ≤ U.j

/-- **Rudin 1.4 (d).** `V` is a subsection of `U`. -/
def IsSubsection (V U : Section Q) : Prop := V.carrier ⊆ U.carrier

/-- **Rudin 1.4 (d).** `V` is a strip of `U`: a subsection whose ends lie in the ends of `U`. -/
def IsStrip (V U : Section Q) : Prop := V.carrier ⊆ U.carrier ∧ V.ends ⊆ U.ends

end Section

/-- **Rudin 1.4 (e).** `G(S)`: the sections `U` such that `S` misses the ends of `U` and `U \ S`
splits into two disjoint sets, open relative to `I`, whose closures contain the two ends.
(Separating sets are `IsSeparator Q.I`, see `isSeparator_iff`.) -/
def G (S : Set E) : Set (Section Q) :=
  {U | Disjoint S U.ends ∧ ∃ A B : Set E, U.carrier \ S = A ∪ B ∧ Disjoint A B ∧
    (∃ O, IsOpen O ∧ A = Q.I ∩ O) ∧ (∃ O, IsOpen O ∧ B = Q.I ∩ O) ∧
    U.end₀ ⊆ closure A ∧ U.end₁ ⊆ closure B}

/-- Rudin's "every section `U ∈ G(S)` contains a section `V ∈ G(S)` with `S ∩ V ∩ K = ∅`". -/
def ShrinksAway (S K : Set E) : Prop := Shrinks Section.carrier Q.G S K

/-- Property (2) of the separating sets in **Lemma 4**: `I \ S` splits into two mutually
separated sets, each meeting every section that meets `S`. -/
def Lemma4Prop (S : Set E) : Prop :=
  ∃ D F : Set E, Q.I \ S = D ∪ F ∧ Disjoint (closure D) F ∧ Disjoint D (closure F) ∧
    ∀ U : Section Q, (U.carrier ∩ S).Nonempty →
      (D ∩ U.carrier).Nonempty ∧ (F ∩ U.carrier).Nonempty

end RudinSeq

end Erdos910.Rudin
