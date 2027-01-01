import Submission.Close.Output.Scale

/-! Fix the ternary displacement alphabet without a limiting or
divisibility hypothesis. All rates use the same replication parameter.
The logarithm in the dimension of a slice rounds downward only. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Flags Close.Flags.Kind Close.Output
open BOne.Flag Finset

def height := 376826833937
def boundary := 185363887000
def tags := 42608227600

def dimension (p a : ℕ) := Nat.log 3 (cost p a 1000000)
abbrev Strip (p a : ℕ) := Fin (dimension p a) → ZMod 3
abbrev Shift (p a : ℕ) := Grid (Strip p a) height
abbrev Tag (p a : ℕ) := Grid (Strip p a) tags

theorem height_pos : 0 < height := by decide
theorem boundary_pos : 0 < boundary := by decide
theorem tags_pos : 0 < tags := by decide
theorem counts_ok : tags < boundary ∧ boundary < height := by decide

variable {p a : ℕ} [Fact p.Prime]

theorem field_le (hp : Wide p) : 1000000000000 ≤ p :=
  Nat.le_trans hp (Nat.log2_le_self _)

theorem layer_fit (hp : Wide p) (ha : 0 < a) : Layers p a height := by
  have e : height+1 ≤ p := le_trans (by decide) (field_le hp)
  exact e.trans (by simpa only [pow_one] using! Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show 1 ≤ 100*a by omega))

theorem digits_size (p a : ℕ) : Fintype.card (Strip p a) = 3^(dimension p a) := by
  unfold Strip; rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem piece_upper (p a : ℕ) [Fact p.Prime] :
    Fintype.card (Strip p a) ≤ cost p a 1000000 := by
  rw [digits_size]
  exact Nat.pow_log_le_self _ (pow_pos (Fact.out : p.Prime).pos _).ne'

theorem piece_round (p a : ℕ) :
    cost p a 1000000 < Fintype.card (Strip p a) * 3 := by
  rw [digits_size,← pow_succ,dimension]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem at_least_three (hp : Wide p) (ha : 0 < a) : 3 ≤ Fintype.card (Strip p a) := by
  have h : p ≤ cost p a 1000000 := by
    simpa only [pow_one] using! Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (show 1 ≤ 1000000*a by omega)
  have e := (h.trans_lt (piece_round p a))
  have f := field_le hp
  omega

theorem many_upper (p a i : ℕ) [Fact p.Prime] :
    Fintype.card (Strip p a)^i ≤ cost p a (1000000*i) := by
  apply (Nat.pow_le_pow_left (piece_upper p a) i).trans_eq
  rw [cost,cost,← pow_mul]
  congr 1
  ring

theorem many_lower (hp : Wide p) (ha : 0 < a) (i : ℕ) (hi : i ≤ height)
    (z : ℕ) (hz : z+1 ≤ 1000000*i) :
    cost p a z ≤ Fintype.card (Strip p a)^i := by
  have f : 3^i ≤ p^a := small_exp hp (by decide : 3 ≤ 2^2) (by unfold height at hi; omega)
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Fact.out : p.Prime).pos a)
  calc
    _ = cost p a (z+1) := by rw [cost,cost,← pow_add,add_mul,one_mul]
    _ ≤ cost p a (1000000*i) := raise a hz
    _ = cost p a 1000000 ^ i := by
      rw [cost,cost,← pow_mul]
      congr 1
      ring
    _ ≤ (Fintype.card (Strip p a) * 3)^i := Nat.pow_le_pow_left (piece_round p a).le _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ f

theorem chosen_sizes (hp : Wide p) (ha : 0 < a) :
    Sizes p a height boundary (Fintype.card (Strip p a)) :=
  ⟨many_lower hp ha height le_rfl 376826833936000000 (by decide),
    (many_upper p a boundary).trans (raise _ (by decide)),piece_upper p a⟩

theorem chosen_cut (hp : Wide p) (ha : 0 < a) :
    cost p a 185363886900000000 ≤ Fintype.card (Strip p a)^boundary :=
  many_lower hp ha boundary counts_ok.2.le 185363886900000000 (by decide)

theorem alphabet (p a l : ℕ) [Fact p.Prime] (ha : 0 < a) (hl : 0 < l) :
    Design.Alphabet p a l := by
  rw [Design.Alphabet,site_size,sites_dim]
  exact Search.gt (Search.gt (k := 1000000000000000000*a) (Fact.out : p.Prime).one_lt (Nat.mul_pos (by decide) ha)) hl

end Close.Space
