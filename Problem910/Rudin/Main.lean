import Rudin.Construction

/-!
# Rudin's theorem for the plane, from the interface

`erdos_910.variants.rudin_CH` of formal-conjectures reads

  `(ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧ M.Nontrivial ∧
      ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable`.

We derive it from the existence of a `RudinContinuum` in the plane. What remains is to
construct one (§1–2 of Rudin's paper).
-/

open Set Cardinal

namespace Erdos910.Rudin

theorem mk_plane_le : #(EuclideanSpace ℝ (Fin 2)) ≤ 𝔠 := by
  rw [Cardinal.mk_congr (EuclideanSpace.equiv (Fin 2) ℝ).toEquiv, mk_arrow, mk_real,
    Cardinal.lift_id, mk_fin, Cardinal.lift_natCast]
  exact power_nat_le aleph0_le_continuum

/-- **Rudin's theorem (conditional on a `RudinContinuum` in the plane).** -/
theorem rudin_CH_of_rudinContinuum (R : RudinContinuum (EuclideanSpace ℝ (Fin 2))) :
    ((ℵ₁ : Cardinal.{0}) = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧
      M.Nontrivial ∧ ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by
  intro hCH
  obtain ⟨M, -, hM⟩ := R.exists_rudin_set mk_plane_le hCH
  exact ⟨M, hM⟩

end Erdos910.Rudin
