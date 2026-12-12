import Rudin.Continuum.Prep
import Rudin.Continuum.Lemma3
import Rudin.Continuum.Case2ii
import Rudin.Continuum.Lemma4
import Rudin.Continuum.Existence
import Rudin.Continuum.Indec
import Rudin.Main

/-!
# Assembly: Rudin's continuum is a `RudinContinuum`, hence Rudin's theorem

The proof of `rudin_CH` is complete: it uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
-/

open Set Metric Topology Cardinal

universe u

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

theorem Chain.IsType.mem_star {Γ : Chain E} {x y z : E} (h : Γ.IsType x y z) :
    x ∈ Γ.star ∧ y ∈ Γ.star ∧ z ∈ Γ.star := by
  obtain ⟨hxz, i, hi0, hilen, hy⟩ := h
  have h0 : 0 < Γ.len := by omega
  have hl : Γ.len - 1 < Γ.len := by omega
  have mem : ∀ {w : E} {m : ℕ}, m < Γ.len → w ∈ interior (Γ.link m) → w ∈ Γ.star :=
    fun hm hw => mem_iUnion₂.2 ⟨_, hm, interior_subset hw⟩
  refine ⟨?_, mem (by omega) hy, ?_⟩
  · rcases hxz with ⟨hx, -⟩ | ⟨-, hx⟩
    exacts [mem h0 hx, mem hl hx]
  · rcases hxz with ⟨-, hz⟩ | ⟨hz, -⟩
    exacts [mem hl hz, mem h0 hz]

namespace RudinSeq

variable (Q : RudinSeq E)

theorem abc_mem_star (n : ℕ) : Q.a ∈ (Q.Γ n).star ∧ Q.b ∈ (Q.Γ n).star ∧ Q.c ∈ (Q.Γ n).star := by
  have h := Q.type n
  unfold CycType at h
  split at h
  · exact h.mem_star
  · obtain ⟨hb, hc, ha⟩ := h.mem_star; exact ⟨ha, hb, hc⟩
  · obtain ⟨hc, ha, hb⟩ := h.mem_star; exact ⟨ha, hb, hc⟩

theorem bad_subset_I : Q.bad ⊆ Q.I := by
  rintro x (rfl | rfl | rfl) <;> refine mem_iInter.2 fun n => ?_
  exacts [(Q.abc_mem_star n).1, (Q.abc_mem_star n).2.1, (Q.abc_mem_star n).2.2]

end RudinSeq

namespace Plane

open RudinSeq (Section)

/-- Rudin's continuum, packaged with Lemmas 1, 3, 4 and the Case 2(ii) claim. -/
noncomputable def rudinContinuum : RudinContinuum Plane.E where
  I := Q.I
  indec := Q.isIndecomposable_I
  nontrivial := Q.nontrivial_I
  bad := Q.bad
  bad_sub := Q.bad_subset_I
  bad_countable := ((finite_singleton _).insert _ |>.insert _).countable
  Sct := Section Q
  carrier := Section.carrier
  sec_open U := ⟨interior U.links, isOpen_interior, rfl⟩
  IsStrip := Section.IsStrip
  G := Q.G
  𝒮 := Classical.choose Q.lemma4
  𝒮_sep := (Classical.choose_spec Q.lemma4).1
  𝒮_cofinal := (Classical.choose_spec Q.lemma4).2.1
  two_disjoint := exists_disjoint_separators
  lemma1 := fun _ hS _ h𝒦 hK => lemma1 hS h𝒦 hK
  lemma3 := by
    intro A B hA hB hAB hcomp hc hbad h2
    obtain ⟨T, hT, hTA, hTS⟩ := lemma3_proof hB hcomp hc hbad h2
    refine ⟨T, hT, hTA, fun S hS hSB U hU => ?_⟩
    obtain ⟨V, hV, hVU, hVST⟩ := hTS S hS hSB U hU
    refine ⟨V, hV, hVU, ?_⟩
    rw [← hVST, inter_comm S]
  lemma5 := fun _ _ W hB _ hW S hS hSA =>
    case2ii_proof hB W hW ((Classical.choose_spec Q.lemma4).1 S hS)
      ((Classical.choose_spec Q.lemma4).2.2 S hS) hSA

end Plane

/-- CH in any universe gives CH in `Type`: `Cardinal.lift` preserves `ℵ₁` and `𝔠`. -/
theorem ch_zero_of_ch (h : (ℵ₁ : Cardinal.{u}) = 𝔠) : (ℵ₁ : Cardinal.{0}) = 𝔠 := by
  apply Cardinal.lift_injective.{u, 0}
  simpa using h

/-- **Rudin's theorem** (`erdos_910.variants.rudin_CH`), with exactly the statement of
`FormalConjectures/ErdosProblems/910.lean`, including its universe polymorphism: CH may be
assumed in any universe of cardinals. -/
theorem rudin_CH : (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧
    M.Nontrivial ∧ ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := fun h =>
  rudin_CH_of_rudinContinuum Plane.rudinContinuum (ch_zero_of_ch h)

end Erdos910.Rudin
