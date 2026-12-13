import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm
import Theorems.Thm_ElliottHalberstam_psiMod_sub_thetaMod

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem psiMod_sub_thetaMod_nonneg (x : ℝ) (q : ℕ) (a : ZMod q) :
    0 ≤ psiMod x q a - thetaMod x q a := by
  rw [psiMod_sub_thetaMod]
  exact sum_nonneg fun _ _ ↦ vonMangoldt_nonneg

end ElliottHalberstam
end

open Finset Real ArithmeticFunction
open ElliottHalberstam
open ElliottHalberstam in
theorem solution (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ a : ZMod q, |EPsi x q - ETheta x q| ≤
      (psiMod x q a - thetaMod x q a) +
        (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨u₀, hu₀⟩ := Finite.exists_max
    (fun u : (ZMod q)ˣ ↦ psiMod x q u - thetaMod x q u)
  refine ⟨u₀, ?_⟩
  set B : ℝ := (psiMod x q u₀ - thetaMod x q u₀) +
    (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) with hB
  set F : (ZMod q)ˣ → ℝ := fun u ↦ |psiMod x q u - Chebyshev.psi x / (q.totient : ℝ)| with hF
  set G : (ZMod q)ˣ → ℝ := fun u ↦ |thetaMod x q u - Chebyshev.theta x / (q.totient : ℝ)|
    with hG
  have hmain : ∀ u, |F u - G u| ≤ B := by
    intro u
    have h1 := psiMod_sub_thetaMod_nonneg x q u
    have h2 : 0 ≤ (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) :=
      div_nonneg (sub_nonneg.2 (Chebyshev.theta_le_psi x)) (Nat.cast_nonneg _)
    calc |F u - G u| ≤ |(psiMod x q u - Chebyshev.psi x / (q.totient : ℝ)) -
          (thetaMod x q u - Chebyshev.theta x / (q.totient : ℝ))| := abs_abs_sub_abs_le _ _
      _ = |(psiMod x q u - thetaMod x q u) -
          (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ)| := by
          congr 1; ring
      _ ≤ |psiMod x q u - thetaMod x q u| +
          |(Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ)| := abs_sub _ _
      _ = (psiMod x q u - thetaMod x q u) +
          (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ B := by rw [hB]; linarith [hu₀ u]
  have hFb : BddAbove (Set.range F) := (Set.finite_range F).bddAbove
  have hGb : BddAbove (Set.range G) := (Set.finite_range G).bddAbove
  have e1 : EPsi x q = ⨆ u, F u := rfl
  have e2 : ETheta x q = ⨆ u, G u := rfl
  rw [e1, e2, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun u ↦ ?_
    have := (abs_sub_le_iff.1 (hmain u)).1
    linarith [le_ciSup hGb u]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun u ↦ ?_
    have := (abs_sub_le_iff.1 (hmain u)).2
    linarith [le_ciSup hFb u]
