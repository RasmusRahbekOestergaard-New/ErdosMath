import Mathlib

/-!
# Groups of order `2p`

For an odd prime `p`, every group of order `2p` is cyclic or isomorphic to the dihedral
group `D_p` of order `2p`. Along the way we give a universal property for `DihedralGroup n`:
any `a`, `b` with `a ^ n = 1`, `b * b = 1` and `b * a * b = a⁻¹` define a homomorphism
`DihedralGroup n →* G` sending `r 1 ↦ a`, `sr 0 ↦ b`.
-/

namespace GroupTheoryExtra

open DihedralGroup

variable {G : Type*} [Group G]

section Lift

variable {n : ℕ} {a b : G}

/-- `i ↦ a ^ i.val` on `ZMod n`, a homomorphism when `a ^ n = 1`. -/
private def zmodPow (n : ℕ) (a : G) (i : ZMod n) : G := a ^ i.val

private theorem pow_mod_of_pow_eq_one (ha : a ^ n = 1) (k : ℕ) : a ^ (k % n) = a ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, ha, one_pow, mul_one]

private theorem zmodPow_add [NeZero n] (ha : a ^ n = 1) (i j : ZMod n) :
    zmodPow n a (i + j) = zmodPow n a i * zmodPow n a j := by
  simp only [zmodPow, ZMod.val_add, pow_mod_of_pow_eq_one ha, pow_add]

private theorem zmodPow_zero : zmodPow n a 0 = 1 := by simp [zmodPow]

private theorem zmodPow_neg [NeZero n] (ha : a ^ n = 1) (i : ZMod n) : zmodPow n a (-i) = (zmodPow n a i)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← zmodPow_add ha, neg_add_cancel, zmodPow_zero])

private theorem zmodPow_sub [NeZero n] (ha : a ^ n = 1) (i j : ZMod n) :
    zmodPow n a (j - i) = (zmodPow n a i)⁻¹ * zmodPow n a j := by
  rw [sub_eq_neg_add, zmodPow_add ha, zmodPow_neg ha]

private theorem zmodPow_mul_of_conj (hb : b * b = 1) (hab : b * a * b = a⁻¹) (i : ZMod n) :
    zmodPow n a i * b = b * (zmodPow n a i)⁻¹ := by
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have key : b * zmodPow n a i * b = (zmodPow n a i)⁻¹ := by
    have := conj_pow (a := b) (b := a) (i := i.val)
    rw [hb', hab, inv_pow] at this
    exact this.symm
  calc zmodPow n a i * b = b * (b * zmodPow n a i * b) := by
        rw [← mul_assoc, ← mul_assoc, hb, one_mul]
    _ = b * (zmodPow n a i)⁻¹ := by rw [key]

/-- The universal property of the dihedral group: a homomorphism `DihedralGroup n →* G`
from `a`, `b` with `a ^ n = 1`, `b * b = 1`, `b * a * b = a⁻¹`. -/
private def dihedralLift (n : ℕ) [NeZero n] (a b : G) (ha : a ^ n = 1) (hb : b * b = 1)
    (hab : b * a * b = a⁻¹) : DihedralGroup n →* G where
  toFun
    | r i => zmodPow n a i
    | sr i => b * zmodPow n a i
  map_one' := by
    show zmodPow n a 0 = 1
    exact zmodPow_zero
  map_mul' := by
    rintro (i | i) (j | j)
    · simp only [r_mul_r, zmodPow_add ha]
    · simp only [r_mul_sr, zmodPow_sub ha]
      rw [← mul_assoc (zmodPow n a i), zmodPow_mul_of_conj hb hab, mul_assoc]
    · simp only [sr_mul_r, zmodPow_add ha, mul_assoc]
    · simp only [sr_mul_sr, zmodPow_sub ha]
      rw [mul_assoc b, ← mul_assoc (zmodPow n a i), zmodPow_mul_of_conj hb hab, ← mul_assoc,
        ← mul_assoc, hb, one_mul]

@[simp] private theorem dihedralLift_r [NeZero n] (ha : a ^ n = 1) (hb : b * b = 1) (hab : b * a * b = a⁻¹)
    (i : ZMod n) : dihedralLift n a b ha hb hab (r i) = a ^ i.val := rfl

@[simp] private theorem dihedralLift_sr [NeZero n] (ha : a ^ n = 1) (hb : b * b = 1) (hab : b * a * b = a⁻¹)
    (i : ZMod n) : dihedralLift n a b ha hb hab (sr i) = b * a ^ i.val := rfl

end Lift

private theorem dihedralLift_injective {n : ℕ} [NeZero n] {a b : G} (ha : a ^ n = 1) (hb : b * b = 1)
    (hab : b * a * b = a⁻¹) (hord : orderOf a = n) (hbA : b ∉ Subgroup.zpowers a) :
    Function.Injective (dihedralLift n a b ha hb hab) := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · rw [dihedralLift_r, ← orderOf_dvd_iff_pow_eq_one, hord] at h
    have hi : i.val = 0 := Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt i)
    rw [(ZMod.val_eq_zero i).mp hi, r_zero]
  · rw [dihedralLift_sr] at h
    exact absurd ((eq_inv_of_mul_eq_one_left h) ▸
      Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)) hbA

/-- **Groups of order `2p`.** For an odd prime `p`, a group of order `2p` is either cyclic or
isomorphic to the dihedral group `D_p`. -/
private theorem isCyclic_or_nonempty_mulEquiv_dihedralGroup [Finite G] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 * p) :
    IsCyclic G ∨ Nonempty (G ≃* DihedralGroup p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p (hG ▸ dvd_mul_left p 2)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' 2 (hG ▸ dvd_mul_right 2 p)
  have hAcard : Nat.card (Subgroup.zpowers a) = p := by rw [Nat.card_zpowers, ha]
  have hAindex : (Subgroup.zpowers a).index = 2 := by
    have h := (Subgroup.zpowers a).card_mul_index
    rw [hAcard, hG, mul_comm 2 p] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hAnormal : (Subgroup.zpowers a).Normal := Subgroup.normal_of_index_eq_two hAindex
  have hbA : b ∉ Subgroup.zpowers a := by
    intro h
    have h' := (Subgroup.zpowers a).orderOf_dvd_natCard h
    rw [hb, hAcard] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h').symm
  have hb2 : b * b = 1 := by rw [← sq, ← hb, pow_orderOf_eq_one]
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hAnormal.conj_mem a (Subgroup.mem_zpowers a) b)
  have h2 : b * a ^ k * b⁻¹ = a := by
    rw [hk, hbinv, ← mul_assoc, ← mul_assoc, hb2, one_mul, mul_assoc, hb2, mul_one]
  have hkk : a ^ (k * k) = a ^ (1 : ℤ) := by
    rw [zpow_mul, hk, conj_zpow, h2, zpow_one]
  have hmod := zpow_eq_zpow_iff_modEq.mp hkk
  rw [ha] at hmod
  have hdvd : (p : ℤ) ∣ (k - 1) * (k + 1) := by
    have h := Int.ModEq.dvd hmod.symm
    have e : (k - 1) * (k + 1) = k * k - 1 := by ring
    rw [e]
    exact h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h | h
  · left
    have hk1 : a ^ k = a := by
      rw [← zpow_one a, ← zpow_mul, one_mul]
      apply zpow_eq_zpow_iff_modEq.mpr
      rw [ha]
      exact (Int.modEq_iff_dvd.mpr h).symm
    have hc : Commute a b := by
      have h3 : b * a * b⁻¹ = a := hk ▸ hk1
      exact (mul_inv_eq_iff_eq_mul.mp h3).symm
    apply isCyclic_of_orderOf_eq_card (a * b)
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by
        rw [ha, hb]
        exact (Nat.coprime_primes hp Nat.prime_two).2 hp2), ha, hb, hG, mul_comm]
  · right
    have hk1 : a ^ k = a⁻¹ := by
      rw [← zpow_neg_one]
      apply zpow_eq_zpow_iff_modEq.mpr
      rw [ha]
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      simpa using h
    have hab : b * a * b = a⁻¹ := by rw [← hk1, hk, hbinv]
    have hpow : a ^ p = 1 := ha ▸ pow_orderOf_eq_one a
    have hinj := dihedralLift_injective hpow hb2 hab ha hbA
    have hbij : Function.Bijective (dihedralLift p a b hpow hb2 hab) :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [DihedralGroup.nat_card, hG]⟩
    exact ⟨(MulEquiv.ofBijective _ hbij).symm⟩

end GroupTheoryExtra

theorem solution {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 * p) :
    IsCyclic G ∨ Nonempty (G ≃* DihedralGroup p) :=
  GroupTheoryExtra.isCyclic_or_nonempty_mulEquiv_dihedralGroup hp hp2 hG
