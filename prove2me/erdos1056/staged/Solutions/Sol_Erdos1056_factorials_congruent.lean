import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.Def_Erdos1056
import Theorems.Thm_Erdos1056_chunk_00
import Theorems.Thm_Erdos1056_chunk_01
import Theorems.Thm_Erdos1056_chunk_02
import Theorems.Thm_Erdos1056_chunk_03
import Theorems.Thm_Erdos1056_chunk_04
import Theorems.Thm_Erdos1056_chunk_05
import Theorems.Thm_Erdos1056_chunk_06
import Theorems.Thm_Erdos1056_chunk_07
import Theorems.Thm_Erdos1056_chunk_08
import Theorems.Thm_Erdos1056_chunk_09
import Theorems.Thm_Erdos1056_chunk_10
import Theorems.Thm_Erdos1056_chunk_11
import Theorems.Thm_Erdos1056_chunk_12
import Theorems.Thm_Erdos1056_chunk_13
import Theorems.Thm_Erdos1056_chunk_14
import Theorems.Thm_Erdos1056_chunk_15
import Theorems.Thm_Erdos1056_chunk_16
import Theorems.Thm_Erdos1056_chunk_17
import Theorems.Thm_Erdos1056_chunk_18
import Theorems.Thm_Erdos1056_chunk_19
import Theorems.Thm_Erdos1056_chunk_20
import Theorems.Thm_Erdos1056_chunk_21
import Theorems.Thm_Erdos1056_chunk_22
import Theorems.Thm_Erdos1056_chunk_23
import Theorems.Thm_Erdos1056_chunk_24
import Theorems.Thm_Erdos1056_chunk_25
import Theorems.Thm_Erdos1056_chunk_26
import Theorems.Thm_Erdos1056_chunk_27
import Theorems.Thm_Erdos1056_chunk_28
import Theorems.Thm_Erdos1056_chunk_29
import Theorems.Thm_Erdos1056_chunk_30
import Theorems.Thm_Erdos1056_chunk_31
import Theorems.Thm_Erdos1056_chunk_32
import Theorems.Thm_Erdos1056_chunk_33
import Theorems.Thm_Erdos1056_chunk_34
import Theorems.Thm_Erdos1056_chunk_35
import Theorems.Thm_Erdos1056_chunk_36
import Theorems.Thm_Erdos1056_chunk_37
import Theorems.Thm_Erdos1056_chunk_38
import Theorems.Thm_Erdos1056_chunk_39
import Theorems.Thm_Erdos1056_chunk_40
import Theorems.Thm_Erdos1056_chunk_41
import Theorems.Thm_Erdos1056_chunk_42

open Finset Nat

open Nat

theorem mod_split {p a b c r s : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (h1 : (∏ x ∈ Ico a b, x) % p = r)
    (h2 : (∏ x ∈ Ico b c, x) % p = s) : (∏ x ∈ Ico a c, x) % p = r * s % p := by
  rw [← prod_Ico_consecutive _ hab hbc, Nat.mul_mod, h1, h2]

theorem fact_0 : (45566)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  rw [← Finset.prod_Ico_id_eq_factorial, show (45566 + 1 : ℕ) = 45567 from rfl]
  exact h.trans (by decide)

theorem fact_1 : (291444)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  rw [← Finset.prod_Ico_id_eq_factorial, show (291444 + 1 : ℕ) = 291445 from rfl]
  exact h.trans (by decide)

theorem fact_2 : (1119644)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  rw [← Finset.prod_Ico_id_eq_factorial, show (1119644 + 1 : ℕ) = 1119645 from rfl]
  exact h.trans (by decide)

theorem fact_3 : (3438999)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  rw [← Finset.prod_Ico_id_eq_factorial, show (3438999 + 1 : ℕ) = 3439000 from rfl]
  exact h.trans (by decide)

theorem fact_4 : (3614660)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  rw [← Finset.prod_Ico_id_eq_factorial, show (3614660 + 1 : ℕ) = 3614661 from rfl]
  exact h.trans (by decide)

theorem fact_5 : (4448849)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  rw [← Finset.prod_Ico_id_eq_factorial, show (4448849 + 1 : ℕ) = 4448850 from rfl]
  exact h.trans (by decide)

theorem fact_6 : (5767103)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  rw [← Finset.prod_Ico_id_eq_factorial, show (5767103 + 1 : ℕ) = 5767104 from rfl]
  exact h.trans (by decide)

theorem fact_7 : (11242336)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  rw [← Finset.prod_Ico_id_eq_factorial, show (11242336 + 1 : ℕ) = 11242337 from rfl]
  exact h.trans (by decide)

theorem fact_8 : (11684541)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_16
  rw [← Finset.prod_Ico_id_eq_factorial, show (11684541 + 1 : ℕ) = 11684542 from rfl]
  exact h.trans (by decide)

theorem fact_9 : (12800791)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_16
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_17
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_18
  rw [← Finset.prod_Ico_id_eq_factorial, show (12800791 + 1 : ℕ) = 12800792 from rfl]
  exact h.trans (by decide)

theorem fact_10 : (18784810)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_16
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_17
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_18
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_19
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_20
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_21
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_22
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_23
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_24
  rw [← Finset.prod_Ico_id_eq_factorial, show (18784810 + 1 : ℕ) = 18784811 from rfl]
  exact h.trans (by decide)

theorem fact_11 : (19897411)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_16
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_17
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_18
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_19
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_20
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_21
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_22
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_23
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_24
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_25
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_26
  rw [← Finset.prod_Ico_id_eq_factorial, show (19897411 + 1 : ℕ) = 19897412 from rfl]
  exact h.trans (by decide)

theorem fact_12 : (19969551)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_16
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_17
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_18
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_19
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_20
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_21
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_22
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_23
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_24
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_25
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_26
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_27
  rw [← Finset.prod_Ico_id_eq_factorial, show (19969551 + 1 : ℕ) = 19969552 from rfl]
  exact h.trans (by decide)

theorem fact_13 : (23762668)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_16
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_17
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_18
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_19
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_20
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_21
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_22
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_23
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_24
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_25
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_26
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_27
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_28
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_29
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_30
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_31
  rw [← Finset.prod_Ico_id_eq_factorial, show (23762668 + 1 : ℕ) = 23762669 from rfl]
  exact h.trans (by decide)

theorem fact_14 : (33505794)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_16
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_17
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_18
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_19
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_20
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_21
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_22
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_23
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_24
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_25
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_26
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_27
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_28
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_29
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_30
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_31
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_32
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_33
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_34
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_35
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_36
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_37
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_38
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_39
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_40
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_41
  rw [← Finset.prod_Ico_id_eq_factorial, show (33505794 + 1 : ℕ) = 33505795 from rfl]
  exact h.trans (by decide)

theorem fact_15 : (34394461)! % 34614961 = 33919633 := by
  have h := Erdos1056.chunk_00
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_01
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_02
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_03
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_04
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_05
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_06
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_07
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_08
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_09
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_10
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_11
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_12
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_13
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_14
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_15
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_16
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_17
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_18
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_19
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_20
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_21
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_22
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_23
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_24
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_25
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_26
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_27
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_28
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_29
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_30
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_31
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_32
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_33
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_34
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_35
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_36
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_37
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_38
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_39
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_40
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_41
  have h := mod_split (by decide) (by decide) h Erdos1056.chunk_42
  rw [← Finset.prod_Ico_id_eq_factorial, show (34394461 + 1 : ℕ) = 34394462 from rfl]
  exact h.trans (by decide)

theorem solution : ∀ m ∈ ([45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461] : List ℕ), m ! % 34614961 = 33919633 := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fact_0, fact_1, fact_2, fact_3, fact_4, fact_5, fact_6, fact_7, fact_8, fact_9, fact_10, fact_11, fact_12, fact_13, fact_14, fact_15]
