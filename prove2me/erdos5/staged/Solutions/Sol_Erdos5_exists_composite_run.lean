import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5
theorem solution (a : ℕ → ℕ) (w U : ℕ)
    (hcover : ∀ m ∈ Icc 1 U, ∃ p, p.Prime ∧ p ≤ w ∧ m ≡ a p [MOD p]) :
    ∃ N, w ≤ N ∧ N ≤ (w + 1) * primorial w ∧ ∀ m ∈ Icc 1 U, ¬ (N + m).Prime := by
  classical
  set t := (range (w + 1)).filter Nat.Prime with ht
  have hs : ∀ p ∈ t, (id p : ℕ) ≠ 0 := fun p hp => (mem_filter.1 hp).2.ne_zero
  have hpp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime id) := fun p hp q hq hpq =>
    (Nat.coprime_primes (mem_filter.1 hp).2 (mem_filter.1 hq).2).2 hpq
  set N₀ := Nat.chineseRemainderOfFinset (fun p => p - a p % p) id t hs hpp with hN₀
  have hlt : (N₀ : ℕ) < primorial w := Nat.chineseRemainderOfFinset_lt_prod _ _ hs hpp
  have hprimorial : 0 < primorial w := primorial_pos w
  refine ⟨N₀ + w * primorial w, ?_, ?_, fun m hm hprime => ?_⟩
  · exact le_trans (Nat.le_mul_of_pos_right w hprimorial) (Nat.le_add_left _ _)
  · rw [add_mul, one_mul, add_comm]; exact Nat.add_le_add_left hlt.le _
  · obtain ⟨p, hp, hpw, hmp⟩ := hcover m hm
    have hpt : p ∈ t := mem_filter.2 ⟨mem_range.2 (by omega), hp⟩
    have h1 : (N₀ : ℕ) ≡ p - a p % p [MOD p] := N₀.2 p hpt
    have hpdvd : p ∣ primorial w := dvd_prod_of_mem (fun p => p) hpt
    have h2 : (N₀ : ℕ) + w * primorial w + m ≡ (p - a p % p) + 0 + a p % p [MOD p] := by
      refine (h1.add ?_).add (hmp.trans (Nat.mod_modEq _ _).symm)
      exact (Nat.modEq_zero_iff_dvd).2 (dvd_mul_of_dvd_right hpdvd w)
    have h3 : (p - a p % p) + 0 + a p % p = p := by
      have := Nat.mod_lt (a p) hp.pos; omega
    rw [h3] at h2
    have hdvd : p ∣ (N₀ : ℕ) + w * primorial w + m :=
      (Nat.modEq_zero_iff_dvd).1 (h2.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
    have heq := (Nat.prime_dvd_prime_iff_eq hp hprime).1 hdvd
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    have : w ≤ w * primorial w := Nat.le_mul_of_pos_right w hprimorial
    omega
