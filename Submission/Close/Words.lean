import Submission.Close.Port
import Mathlib.Tactic.Ring

/-! Uniform word-width conversion. The code does not receive n's bit length. -/
namespace Close.Words

def budget (n k : ℕ) : ℕ := (n+2)^k
def digitLimit (n k : ℕ) : ℕ := k*(2*(n.log2+1)) + 1
def width (k : ℕ) := 2*k+7

theorem size (n : ℕ) : n+2 ≤ 2^(2*(n.log2+1)) := by
  have hn : n < 2^(n.log2+1) := Nat.lt_log2_self
  have hp : 0 < 2^(n.log2+1) := Nat.pow_pos (by decide)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n.log2+1+1 ≤ 2*(n.log2+1) by omega))
  rw [Nat.pow_succ]
  omega

theorem fits (n k : ℕ) : budget n k ≤ 2^(k*(2*(n.log2+1))) := by
  rw [Nat.mul_comm k, Nat.pow_mul]
  exact Nat.pow_le_pow_left (size n) k

theorem wide {n k w : ℕ} (h : w ≤ budget n k) : (w : ℤ) < 2^digitLimit n k := by
  have base := h.trans (fits n k)
  have pos : 0 < 2^(k*(2*(n.log2+1))) := Nat.pow_pos (by decide)
  have q : w < 2^digitLimit n k := by rw [digitLimit, Nat.pow_succ]; omega
  exact_mod_cast q

theorem linear {n k : ℕ} (hk : 1 ≤ k) : n+2 ≤ budget n k := by
  simpa [budget] using Nat.pow_le_pow_right (show 0 < n+2 by omega) hk

theorem enough {n k B W : ℕ} (space : B < 32*budget n k)
    (words : width k * (n.log2+1) ≤ W) :
    0 < W ∧ B < 2^(W-1) := by
  unfold width at words
  rw [Nat.add_mul, Nat.mul_assoc] at words
  have e : k * (2*(n.log2+1)) = 2 * (k*(n.log2+1)) := by ring
  refine ⟨by omega, space.trans_le ?_⟩
  have h := Nat.mul_le_mul_left 32 (fits n k)
  apply h.trans
  change 2^5 * 2^(k*(2*(n.log2+1))) ≤ 2^(W-1)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dense {n k W : ℕ} {xs : List ℤ} (hk : 1 ≤ k) (hx : xs.length = 2*n)
    (words : width k * (n.log2+1) ≤ W) :
    0 < W ∧ Port.bound 2 0 n xs (16+3*n) (budget n k) < 2^(W-1) := by
  have base := linear (n := n) hk
  exact enough (by unfold Port.bound Port.peak; omega) words

theorem decision {n k W s w : ℕ} (x : Fin n → ℤ) (hk : 1 ≤ k)
    (hs : s ≤ budget n k) (hw : w ≤ budget n k)
    (words : width k * (n.log2+1) ≤ W) :
    0 < W ∧ Port.bound 1 0 n (List.ofFn x) s w < 2^(W-1) := by
  have base := linear (n := n) hk
  apply enough _ words
  unfold Port.bound Port.peak
  rw [List.length_ofFn]
  omega

end Close.Words
