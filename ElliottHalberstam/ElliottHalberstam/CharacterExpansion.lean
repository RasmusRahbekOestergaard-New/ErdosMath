/-
Expansion of `ψ(x; q, a)` over Dirichlet characters.
-/
import ElliottHalberstam.Basic
import ElliottHalberstam.LargeSieveCharacters

/-!
# Expansion of `ψ(x; q, a)` over Dirichlet characters

The first step of Bombieri–Vinogradov: for `a` coprime to `q`,

`ψ(x; q, a) = (1/φ(q)) ∑_{χ mod q} χ̄(a) ψ(x, χ)`, where `ψ(x, χ) = ∑_{n ≤ x} Λ(n) χ(n)`

(`psiMod_eq_sum_characters`).
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- The twisted Chebyshev function `ψ(x, χ) = ∑_{n ≤ x} Λ(n) χ(n)`. -/
noncomputable def psiChar (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)

/-- `φ(q) ψ(x; q, a) = ∑_χ χ̄(a) ψ(x, χ)` for `a` coprime to `q`. -/
theorem totient_mul_psiMod {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℂ) * (psiMod x q a : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ := by
  simp only [psiChar, mul_sum]
  rw [sum_comm, psiMod, Complex.ofReal_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have h := sum_conj_char_mul_char (a : ZMod q) (n : ZMod q)
  calc _ = (Λ n : ℂ) * ∑ χ : DirichletCharacter ℂ q,
        (starRingEnd ℂ) (χ a) * χ (n : ZMod q) := by
        rw [h]
        by_cases hn : (n : ZMod q) = a
        · simp [hn, a.isUnit, mul_comm]
        · have hn' : ¬ ((a : ZMod q) = n) := fun h ↦ hn h.symm
          simp [hn, hn']
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun χ _ ↦ by ring

/-- `ψ(x; q, a) = (1/φ(q)) ∑_χ χ̄(a) ψ(x, χ)` for `a` coprime to `q`. -/
theorem psiMod_eq_sum_characters {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (psiMod x q a : ℂ) =
      (∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ) / q.totient := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  rw [← totient_mul_psiMod, mul_div_cancel_left₀ _ hφ]

/-- The character-sum bound for one residue class: for `a` coprime to `q`,
`φ(q) |ψ(x; q, a) − ψ(x)/φ(q)| ≤ |ψ(x, χ₀) − ψ(x)| + ∑_{χ ≠ χ₀} |ψ(x, χ)|`. -/
theorem totient_mul_abs_psiMod_sub_le {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℝ) * |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)| ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have h := totient_mul_psiMod x a
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))] at h
  have h1 : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 := MulChar.one_apply_coe a
  rw [h1, map_one, one_mul] at h
  have key : (((q.totient : ℝ) * (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) : ℝ) : ℂ) =
      (psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)) +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
          (starRingEnd ℂ) (χ a) * psiChar x χ := by
    rw [mul_sub, mul_div_cancel₀ _ hφ.ne']
    push_cast
    rw [h]; ring
  have habs : (q.totient : ℝ) * |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)| =
      ‖(((q.totient : ℝ) * (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφ]
  rw [habs, key]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  refine sum_le_sum fun χ _ ↦ ?_
  rw [norm_mul, RCLike.norm_conj, χ.unit_norm_eq_one a, one_mul]

/-- `φ(q) E_ψ(x; q) ≤ |ψ(x, χ₀) − ψ(x)| + ∑_{χ ≠ χ₀} |ψ(x, χ)|`. -/
theorem totient_mul_EPsi_le {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * EPsi x q ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have : Nonempty (ZMod q)ˣ := ⟨1⟩
  rw [← le_div_iff₀' hφ]
  refine ciSup_le fun a ↦ ?_
  rw [le_div_iff₀' hφ]
  exact totient_mul_abs_psiMod_sub_le x a

end ElliottHalberstam
