import Submission.Close.Output.Dimensions

/-! Exact arithmetic for the layer enumeration, node count, bank
padding and the powers of the two selector bases. None of the proofs
expand a power of the chosen prime. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Close.Choose Close.Choose.Dispatch Close.Tensor.Transform

def Wide (p : ℕ) := 1000000000000 ≤ p.log2
def coreLimit (p a l : ℕ) := p^(1684996155000000000*a*l)
def tailLimit (p a l : ℕ) := p^(129639958132000000*a*l)
def jointLimit (p a l : ℕ) := p^(1814636113132000000*a*l)
def unitLimit (p a : ℕ) := p^(1814636113500000000*a)

variable {p a J l : ℕ} [Fact p.Prime]

theorem Wide.space (hp : Wide p) : 1000000 ≤ p.log2 :=
  le_trans (by decide : 1000000 ≤ 1000000000000) hp

private theorem lower_aux (n : ℕ) (h : n ≤ p.log2) : 2^n ≤ p :=
  (Nat.le_log2 (Fact.out : p.Prime).pos.ne').mp h

theorem Wide.lower (hp : Wide p) : 2^1000000000000 ≤ p :=
  lower_aux _ hp

theorem small_exp {u z r : ℕ} (hp : Wide p) (h : u ≤ 2^r)
    (e : r*z ≤ 1000000000000*a) :
    u^z ≤ p^a := by
  refine (Nat.pow_le_pow_left h z).trans ?_
  rw [← pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left hp.lower a)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) e

theorem tail_nodes (hp : Wide p) (a l : ℕ) :
    (2*p-1)^((129639958131000000*a)*l) ≤ tailLimit p a l := by
  have e : 2^(129639958131000000*a) ≤ p^(1000000*a) :=
    small_exp hp (by decide : 2 ≤ 2^1) (by omega)
  apply le_trans (Nat.pow_le_pow_left (Nat.sub_le (2*p) 1) _)
  rw [tailLimit,pow_mul (2*p),mul_pow,pow_mul p (129639958132000000*a)]
  apply Nat.pow_le_pow_left
  apply le_trans (Nat.mul_le_mul_right _ e)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

theorem tail_words (p a l : ℕ) [Fact p.Prime] :
    Fintype.card (tail p a)^l ≤ tailLimit p a l := by
  rw [tailLimit,pow_mul p (129639958132000000*a)]
  simp only [tail,Digits,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)) _

theorem product_room (p a l : ℕ) : coreLimit p a l * tailLimit p a l = jointLimit p a l := by
  rw [coreLimit,tailLimit,jointLimit,← pow_add]
  congr 1
  ring

theorem cap_joint (p a l : ℕ) [Fact p.Prime] : cap p a l ≤ jointLimit p a l := by
  rw [cap,radix,limit,← pow_add,jointLimit,pow_mul p (1814636113132000000*a)]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)) _

theorem two_cap (b : Design.Alphabet p a l) : 2 ≤ cap p a l := by
  unfold Design.Alphabet at b
  rw [site_size,sites_dim] at b
  exact (show 2 ≤ radix p a ^ l from b).trans (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _)

theorem layer_room (layers : Layers p a J) (l : ℕ) :
    J^l * jointLimit p a l ≤ allowance p a l := by
  have h := (Nat.le_succ J).trans layers
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h l))
  rw [jointLimit,allowance,← pow_mul,← pow_add,← add_mul]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_right _ (by omega))

theorem unit_power (p a l : ℕ) : (unitLimit p a)^l = allowance p a l := by
  rw [unitLimit,allowance,← pow_mul]

end Close.Space
