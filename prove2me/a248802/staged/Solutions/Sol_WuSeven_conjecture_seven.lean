import Mathlib.Data.Nat.Prime.Basic
import Theorems.Thm_WuSeven_exact_minFac

theorem solution (n : ℕ) (hn : n % 29 ≠ 19) :
    (2 ^ (2 ^ (300 * n + 68) + 2) + 3 : ℕ).minFac = 2251 :=
  (WuSeven.exact_minFac n).trans (if_neg hn)
