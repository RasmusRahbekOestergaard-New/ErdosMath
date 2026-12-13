import Mathlib
import Definitions.Def_Rudin_Composants

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

/-- Rudin's "every section `U ∈ G(S)` contains a section `V ∈ G(S)` such that `S ∩ V ∩ K = ∅`". -/
def Shrinks {ι : Type} (c : ι → Set E) (G : Set E → Set ι) (S K : Set E) : Prop :=
  ∀ U ∈ G S, ∃ V ∈ G S, c V ⊆ c U ∧ S ∩ c V ∩ K = ∅

/-- What §3–4 of Rudin's paper use about the continuum `I` of §1–2.

* `Sct` is the type of sections (with their defining data) and `carrier U` the set of points of
  `U`; `IsStrip X U` means `X` is a strip of `U`, and `G S` is Rudin's `G(S)`.
* `bad` stands for the three points `a, b, c`.
* `𝒮` is the collection of separating sets of Lemma 4. -/
structure RudinContinuum (E : Type) [MetricSpace E] where
  I : Set E
  indec : IsIndecomposable I
  nontrivial : I.Nontrivial
  bad : Set E
  bad_sub : bad ⊆ I
  bad_countable : bad.Countable
  Sct : Type
  carrier : Sct → Set E
  sec_open : ∀ U, ∃ O, IsOpen O ∧ carrier U = I ∩ O
  IsStrip : Sct → Sct → Prop
  G : Set E → Set Sct
  𝒮 : Set (Set E)
  𝒮_sep : ∀ S ∈ 𝒮, IsSeparator I S
  /-- Lemma 4 (1). -/
  𝒮_cofinal : ∀ R, IsSeparator I R → ∃ S ∈ 𝒮, S ⊆ R
  two_disjoint : ∃ S T, IsSeparator I S ∧ IsSeparator I T ∧ Disjoint S T
  /-- Lemma 1. -/
  lemma1 : ∀ S, IsSeparator I S → ∀ 𝒦 : Set (Set E), 𝒦.Countable →
    (∀ K ∈ 𝒦, (∃ p ∈ I, K = composant I p) ∨ Shrinks carrier G S K) → ∃ x ∈ S, ∀ K ∈ 𝒦, x ∉ K
  /-- Lemma 3. -/
  lemma3 : ∀ A B : Set E, A ⊆ I → B ⊆ I → Disjoint A B →
    (∀ p, ¬ ((composant I p ∩ A).Nonempty ∧ (composant I p ∩ B).Nonempty)) →
    (A ∪ B).Countable → (B \ bad).Nonempty →
    (∀ W, (carrier W ∩ B).Nonempty → ∃ X S, IsStrip X W ∧ IsSeparator I S ∧ Disjoint S A ∧
      X ∈ G S ∧ ∀ U ∈ G S, (carrier U ∩ B).Nonempty) →
    ∃ T, IsSeparator I T ∧ Disjoint T A ∧
      ∀ S, IsSeparator I S → Disjoint S B → Shrinks carrier G S T
  /-- The claim proved in Case 2(ii) of §3 (from Lemmas 2 and 4 and the geometry of sections). -/
  lemma5 : ∀ (A B : Set E) (W : Sct), B ⊆ I → (carrier W ∩ B).Nonempty →
    (∀ X S, IsStrip X W → IsSeparator I S → Disjoint S A → X ∈ G S →
      ∃ U ∈ G S, Disjoint (carrier U) B) →
    ∀ S ∈ 𝒮, Disjoint S A → Shrinks carrier G S (carrier W ∩ closure B)

section Comp

variable {K : Set E}

end Comp

namespace RudinContinuum

variable (R : RudinContinuum E)

/-- Rudin's `frakB`: countable subsets of `I` with at most one point on any composant. -/
def frakB : Set (Set E) :=
  {B | B.Countable ∧ B ⊆ R.I ∧ ∀ p ∈ B, ∀ q ∈ B, q ∈ composant R.I p → q = p}

/-- The data `(A_α, Z_α, 𝒦_α)` of Rudin's induction. -/
structure St (E : Type) where
  A : Set E
  Z : Set E
  𝒦 : Set (Set E)

/-- Rudin's induction hypotheses H1–H5 (with `A ⊆ I` and `bad ⊆ Z` added for convenience;
the monotonicity part of H1 is `Mono`). -/
structure Inv (s : St E) : Prop where
  sub : s.A ⊆ R.I
  h1 : Disjoint s.A s.Z
  h2 : ∀ p ∈ s.A, composant R.I p \ {p} ⊆ s.Z
  h3 : s.A.Countable
  h4c : s.𝒦.Countable
  h4 : s.Z ⊆ ⋃₀ s.𝒦
  bad : R.bad ⊆ s.Z
  h5 : ∀ S ∈ R.𝒮, ∀ K ∈ s.𝒦,
    (S ∩ s.A).Nonempty ∨ (∃ p ∈ R.I, K = composant R.I p) ∨ Shrinks R.carrier R.G S K

/-- Monotonicity of the induction data. -/
structure Mono (s s' : St E) : Prop where
  A : s.A ⊆ s'.A
  Z : s.Z ⊆ s'.Z
  𝒦 : s.𝒦 ⊆ s'.𝒦

theorem Mono.trans {s s' s'' : St E} (h : Mono s s') (h' : Mono s' s'') : Mono s s'' :=
  ⟨h.A.trans h'.A, h.Z.trans h'.Z, h.𝒦.trans h'.𝒦⟩

/-- The targets enumerated by the CH function `f`. -/
abbrev Tgt := {B // B ∈ R.frakB} ⊕ {S // S ∈ R.𝒮}

/-- What a step must achieve for the target `t` (used in §4). -/
def Handled : R.Tgt → St E → St E → Prop
  | Sum.inr S, _, s' => (S.1 ∩ s'.A).Nonempty
  | Sum.inl B, s, s' => (B.1 \ s.Z).Nonempty →
      (∃ T, IsSeparator R.I T ∧ T \ B.1 ⊆ s'.Z) ∨
      (∃ W, (R.carrier W ∩ (B.1 \ s.Z)).Nonempty ∧
        (R.carrier W ∩ closure (B.1 \ s.Z)) \ s.A ⊆ s'.Z)

/-- The initial data: `A = ∅`, `Z` and `𝒦` the composants of the bad points. -/
def init : St E :=
  ⟨∅, ⋃ p ∈ R.bad, composant R.I p, (fun p => composant R.I p) '' R.bad⟩

variable {R}

end RudinContinuum

end Erdos910.Rudin
