import Mathlib
import Definitions.Def_E5_Rho

open Finset
open Erdos5
open Classical
theorem solution (d : ℕ) (hd : d ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    ((#{b ∈ m.divisors | ∀ p ∈ d.primeFactors, ¬ p ∣ b} : ℕ) : ℝ) ≤ rho d m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [rho_one]
      have : #{b ∈ Nat.divisors 1 | ∀ p ∈ d.primeFactors, ¬ p ∣ b} ≤ 1 := by
        refine (card_filter_le _ _).trans ?_
        simp
      exact_mod_cast this
    · set p := m.minFac with hp
      have hpp : p.Prime := Nat.minFac_prime hm1
      obtain ⟨m', hm'⟩ : p ∣ m := Nat.minFac_dvd m
      have hm'0 : m' ≠ 0 := by rintro rfl; simp at hm'; exact hm hm'
      have hlt : m' < m := by
        rw [hm']; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm'0) hpp.one_lt
      have hih := ih m' hlt hm'0
      have hrho : rho d m = (if p ∣ d then 1 else 2) * rho d m' := by
        rw [hm', rho_mul d hpp.ne_zero hm'0, rho_prime d hpp]
      set D : ℕ → Finset ℕ := fun k => {b ∈ k.divisors | ∀ q ∈ d.primeFactors, ¬ q ∣ b} with hD
      have hnotdvd : ∀ b, b ∣ p * m' → ¬ p ∣ b → b ∣ m' := fun b hb hpb =>
        (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_comm.1
          ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpb))) hb)
      by_cases hpd : p ∣ d
      · have hsub : D m ⊆ D m' := by
          intro b hb
          simp only [hD, mem_filter, Nat.mem_divisors] at hb ⊢
          have hpb : ¬ p ∣ b := hb.2 p (Nat.mem_primeFactors.2 ⟨hpp, hpd, hd⟩)
          exact ⟨⟨hnotdvd b (hm' ▸ hb.1.1) hpb, hm'0⟩, hb.2⟩
        rw [hrho, if_pos hpd, one_mul]
        exact le_trans (by exact_mod_cast card_le_card hsub) hih
      · have hsub : D m ⊆ D m' ∪ (D m').image (p * ·) := by
          intro b hb
          simp only [hD, mem_filter, Nat.mem_divisors, mem_union, mem_image] at hb ⊢
          by_cases hpb : p ∣ b
          · right
            obtain ⟨c, rfl⟩ := hpb
            refine ⟨c, ⟨⟨?_, hm'0⟩, fun q hq hqc => hb.2 q hq (hqc.mul_left p)⟩, rfl⟩
            have := hb.1.1
            rw [hm'] at this
            exact (Nat.mul_dvd_mul_iff_left hpp.pos).1 this
          · exact Or.inl ⟨⟨hnotdvd b (hm' ▸ hb.1.1) hpb, hm'0⟩, hb.2⟩
        rw [hrho, if_neg hpd]
        have hcard : #(D m) ≤ #(D m') + #(D m') :=
          (card_le_card hsub).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left card_image_le _))
        have : ((#(D m) : ℕ) : ℝ) ≤ #(D m') + #(D m') := by exact_mod_cast hcard
        linarith
