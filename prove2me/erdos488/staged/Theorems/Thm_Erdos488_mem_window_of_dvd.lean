import Mathlib
import Definitions.Def_E488_Counting

open Finset
open scoped Classical
open Erdos488

theorem Erdos488.mem_window_of_dvd {T a k : ℕ} (ha : a ∈ S) (hTa : T < a) (hk : 1 ≤ k)
    (hkn : k ≤ 67 * T - 1) (hak : a ∣ k) : k ∈ S ∧ T < k := by sorry
