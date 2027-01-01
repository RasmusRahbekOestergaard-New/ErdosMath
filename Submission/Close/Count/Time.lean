import Submission.Close.Count.Bounds
import Submission.Close.Space.Working
import Submission.Close.Search.Compiler

/-! Convert the finite word charges to a single exponential base
per packed coordinate and one logarithmic factor. The binary already
pays separately for simulation of every source instruction. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Count
open Close.Color Close.Join Close.Join.Sheet Close.Choose Close.Score
open Finset BOne.Mixed
open Close.Choose.Dispatch

variable {P A E U W : Type} {l J p a b h k g c R R₁ R₂ : ℕ} [Fact p.Prime]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    {D : Type} {F V : D → Type} [Fintype D] [Nonempty D]
    [∀ t, Fintype (F t)] [∀ t, Fintype (V t)] [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V)

def rate (p a b g y t f z : ℕ) :=
  max 1 (max (J^l * t) (max f (max z (Count.estimate S p a b g y))))

theorem kernel (m k l J t : ℕ) :
    Layout.operations l J k (t^k) m = 8 * (J^l*t)^(m*k) := by
  rw [Layout.operations,show k*l = l*k from Nat.mul_comm k l,pow_mul J,← mul_pow,
    ← pow_mul,mul_comm m]

theorem time_le {y t f z N : ℕ} (hp : 0 < p) (hy : 0 < y)
    (h : rate S p a b g y t f z ≤ N) (m k : ℕ) (W : Type) [Fintype W] :
    Dispatch.time S W p a b g k (t^k) (f^k) (z^k) m ≤
      N^(m*k) * (depth (High l P A) (Ax l E) (Ax l U) (Ax l W) F (m*k) + 241) := by
  simp only [rate,max_le_iff] at h
  obtain ⟨hn,ht,hf,hz,hq⟩ := h
  have q := (expenses_iff S hp hy).mpr hq
  have w := work S q hy hp (Ax l W) (m*k)
  have o : 1 ≤ N^(m*k) := Nat.one_le_pow _ _ hn
  unfold Dispatch.time Dispatch.ticks
  rw [kernel,← pow_mul f,← pow_mul z,mul_comm k m]
  have c := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left ht (m*k))
  have u := Nat.mul_le_mul_left 151 (Nat.pow_le_pow_left hf (m*k))
  have v := Nat.mul_le_mul_left 75 (Nat.pow_le_pow_left hz (m*k))
  exact (Nat.add_le_add u (Nat.add_le_add v (Nat.add_le_add (Nat.add_le_add c w) o))).trans_eq
    (by ring)

theorem elapsed {n d m P T : ℕ} (code : Launch.Binary) (h : d ≤ n.log2)
    (s : T ≤ P*(m*d+241)) :
    code.time n T ≤ Launch.envelope (code.factor*(m+242)) (code.power+1) n P := by
  let L := n.log2+2
  have a : 1 ≤ L := by unfold L; omega
  have e : d ≤ L := by unfold L; omega
  have u : m*d+241 ≤ (m+242)*L := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ e)
      (le_trans (by decide : 241 ≤ 242) (Nat.le_mul_of_pos_right _ a))
  have c : T+1 ≤ (P+1)*((m+242)*L) := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (s.trans (Nat.mul_le_mul_left _ u)) (by omega)
  exact (Nat.mul_le_mul_right (L^code.power) (Nat.mul_le_mul_left code.factor c)).trans_eq
    (by rw [Launch.envelope,pow_succ]; unfold L; ring)

end Close.Count
