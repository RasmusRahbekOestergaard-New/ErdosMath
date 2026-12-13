import Definitions.Def_Erdos1056

open Finset

theorem Erdos1056.prodTree_Ico (p d : ℕ) {a b : ℕ} (hab : a ≤ b) (hd : b - a ≤ 64 * 2 ^ d) :
    (∏ x ∈ Ico a b, x) % p = Erdos1056.prodTree p d a (b - a) := by sorry
