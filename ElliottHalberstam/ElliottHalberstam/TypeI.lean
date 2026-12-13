/-
The type I sums in Vaughan's identity, twisted by a non-principal character.
-/
import ElliottHalberstam.CharacterSums
import ElliottHalberstam.Vaughan

/-!
# Type I sums

For an arithmetic function `f` and a Dirichlet character `χ`, `twist χ f` is `n ↦ f(n) χ(n)`.
Twisting is multiplicative for Dirichlet convolution (`twist_mul`), so

`∑_{n ≤ N} (f * g)(n) χ(n) = ∑_{d ≤ N} f(d) χ(d) ∑_{m ≤ N/d} g(m) χ(m)` (`sum_twist_mul`).

Applied to the term `μ_{≤U} * log` of Vaughan's identity and a non-principal `χ` mod `q`:

`|∑_{n ≤ N} (μ_{≤U} * log)(n) χ(n)| ≤ U q log N` (`norm_sum_typeI_le`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

variable {q : ℕ}

/-- The twist `n ↦ f(n) χ(n)` of an arithmetic function by a Dirichlet character. -/
noncomputable def twist (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℂ :=
  ⟨fun n ↦ (f n : ℂ) * χ (n : ZMod q), by simp⟩

@[simp] theorem twist_apply (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) (n : ℕ) :
    twist χ f n = (f n : ℂ) * χ (n : ZMod q) := rfl

/-- Twisting by a character is multiplicative for Dirichlet convolution. -/
theorem twist_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) :
    twist χ (f * g) = twist χ f * twist χ g := by
  ext n
  simp only [twist_apply, mul_apply, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hn : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.1 hx).1
  rw [← hn]
  push_cast
  rw [map_mul]
  ring

/-- `∑_{n ≤ N} (f * g)(n) χ(n) = ∑_{d ≤ N} f(d) χ(d) ∑_{m ≤ N/d} g(m) χ(m)`. -/
theorem sum_twist_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * χ (n : ZMod q) =
      ∑ d ∈ Ioc 0 N, ((f d : ℂ) * χ (d : ZMod q)) *
        ∑ m ∈ Ioc 0 (N / d), (g m : ℂ) * χ (m : ZMod q) := by
  have h := sum_Ioc_mul_eq_sum_sum (twist χ f) (twist χ g) N
  rw [← twist_mul] at h
  simpa using h

/-- The type I sum of Vaughan's identity:
`|∑_{n ≤ N} (μ_{≤U} * log)(n) χ(n)| ≤ U q log N` for a non-principal character `χ` mod `q`. -/
theorem norm_sum_typeI_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * log) n : ℂ) * χ (n : ZMod q)‖ ≤
      U * (q * Real.log N) := by
  rw [sum_twist_mul]
  have hinner : ∀ d ∈ Ioc 0 N,
      ‖∑ m ∈ Ioc 0 (N / d), ((log m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ q * Real.log N := by
    intro d hd
    have h := norm_sum_char_mul_log_le hχ (N / d)
    have hIoc : Ioc 0 (N / d) = Ico 1 (N / d + 1) := by
      ext m; simp only [mem_Ioc, mem_Ico]; omega
    rw [hIoc]
    have hcomm : ∑ m ∈ Ico 1 (N / d + 1), ((log m : ℝ) : ℂ) * χ (m : ZMod q) =
        ∑ m ∈ Ico 1 (N / d + 1), χ (m : ZMod q) * (Real.log m : ℂ) :=
      sum_congr rfl fun m _ ↦ by rw [log_apply, mul_comm]
    rw [hcomm]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
    rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
    · rw [h0]; simpa using Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.div_le_self N d)
  have hB : 0 ≤ (q : ℝ) * Real.log N :=
    mul_nonneg (Nat.cast_nonneg q) (Real.log_natCast_nonneg N)
  calc ‖∑ d ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q)) *
          ∑ m ∈ Ioc 0 (N / d), ((log m : ℝ) : ℂ) * χ (m : ZMod q)‖
      ≤ ∑ d ∈ Ioc 0 N, (if d ≤ U then (1 : ℝ) else 0) * (q * Real.log N) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul ?_ (hinner d hd) (norm_nonneg _) (by positivity)
        rw [norm_mul, low_apply]
        by_cases hdU : d ≤ U
        · rw [if_pos hdU, if_pos hdU, Complex.norm_real]
          have h1 : ‖((μ d : ℤ) : ℝ)‖ ≤ 1 := by
            rw [Real.norm_eq_abs]; exact_mod_cast abs_moebius_le_one
          simpa using mul_le_mul h1 (χ.norm_le_one _) (norm_nonneg _) zero_le_one
        · simp [hdU]
    _ = ((Ioc 0 N).filter (· ≤ U)).card * (q * Real.log N) := by
        rw [← sum_mul, sum_boole]
    _ ≤ U * (q * Real.log N) := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        have : ((Ioc 0 N).filter (· ≤ U)).card ≤ (Ioc 0 U).card :=
          card_le_card fun d hd ↦ by
            simp only [mem_filter, mem_Ioc] at hd ⊢; omega
        rw [Nat.card_Ioc] at this
        exact_mod_cast this

/-- A general type I bound: if every sum `∑_{m ≤ K} g(m) χ(m)` is at most `B` in absolute value,
then `|∑_{n ≤ N} (f * g)(n) χ(n)| ≤ (∑_{d ≤ N} |f(d)|) B`. -/
theorem norm_sum_twist_mul_le (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (N : ℕ)
    {B : ℝ} (hB : ∀ K, ‖∑ m ∈ Ioc 0 K, (g m : ℂ) * χ (m : ZMod q)‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * χ (n : ZMod q)‖ ≤ (∑ d ∈ Ioc 0 N, |f d|) * B := by
  rw [sum_twist_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul ?_ (hB _) (norm_nonneg _) (abs_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)

/-- `|∑_{m ≤ K} χ(m)| ≤ q` for a non-principal character, written with `ζ`. -/
theorem norm_sum_zeta_twist_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (K : ℕ) :
    ‖∑ m ∈ Ioc 0 K, (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ q := by
  have h := norm_sum_char_Ico_le hχ 1 (K + 1)
  have hIoc : Ioc 0 K = Ico 1 (K + 1) := by
    ext m; simp only [mem_Ioc, mem_Ico]; omega
  rw [hIoc]
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun m hm ↦ ?_)) h
  have hm0 : m ≠ 0 := by have := (mem_Ico.1 hm).1; omega
  simp [hm0]

/-- The second type I sum of Vaughan's identity:
`|∑_{n ≤ N} (μ_{≤U} * Λ_{≤V} * ζ)(n) χ(n)| ≤ U q ∑_{e ≤ V} Λ(e)` for a non-principal character
`χ` mod `q`. -/
theorem norm_sum_typeI'_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U V N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ ≤
      U * (q * ∑ e ∈ Ioc 0 V, Λ e) := by
  have hψ : 0 ≤ ∑ e ∈ Ioc 0 V, Λ e := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hinner : ∀ K, ‖∑ m ∈ Ioc 0 K, ((low Λ V * (ζ : ArithmeticFunction ℝ)) m : ℂ) *
      χ (m : ZMod q)‖ ≤ q * ∑ e ∈ Ioc 0 V, Λ e := by
    intro K
    refine (norm_sum_twist_mul_le χ (low Λ V) _ K (norm_sum_zeta_twist_le hχ)).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
    calc ∑ d ∈ Ioc 0 K, |low Λ V d|
        = ∑ d ∈ (Ioc 0 K).filter (· ≤ V), Λ d := by
          rw [sum_filter]
          refine sum_congr rfl fun d _ ↦ ?_
          rw [low_apply]
          split_ifs
          · exact abs_of_nonneg vonMangoldt_nonneg
          · exact abs_zero
      _ ≤ ∑ e ∈ Ioc 0 V, Λ e :=
          sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
            simp only [mem_filter, mem_Ioc] at hd ⊢; omega) fun _ _ _ ↦ vonMangoldt_nonneg
  rw [mul_assoc]
  refine (norm_sum_twist_mul_le χ _ _ N hinner).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg q) hψ)
  calc ∑ d ∈ Ioc 0 N, |low (μ : ArithmeticFunction ℝ) U d|
      ≤ ∑ d ∈ Ioc 0 N, (if d ≤ U then (1 : ℝ) else 0) := by
        refine sum_le_sum fun d _ ↦ ?_
        rw [low_apply]
        split_ifs
        · have h1 : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          simpa using h1
        · simp
    _ = ((Ioc 0 N).filter (· ≤ U)).card := by rw [sum_boole]
    _ ≤ U := by
        have : ((Ioc 0 N).filter (· ≤ U)).card ≤ (Ioc 0 U).card :=
          card_le_card fun d hd ↦ by
            simp only [mem_filter, mem_Ioc] at hd ⊢; omega
        rw [Nat.card_Ioc] at this
        exact_mod_cast this

end ElliottHalberstam
