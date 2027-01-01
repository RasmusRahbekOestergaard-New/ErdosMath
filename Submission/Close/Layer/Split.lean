import Submission.Close.Layer.Receiver

/-! Select the suffix by a ceiling logarithm inside the RAM. A fixed
extra tensor block is the only loss from the rounding. -/
namespace Close.Slices
open Word3.Ram

def suffix (R B k m : ℕ) := Nat.clog R (B^(m*k))
def first (R B k m : ℕ) := m - suffix R B k m

variable {R B k : ℕ}

theorem fits (hr : 1 < R) (B k m : ℕ) : B^(m*k) ≤ R^(suffix R B k m) :=
  Nat.le_pow_clog hr _

theorem suffix_bound (h : B^k ≤ R) (m : ℕ) : suffix R B k m ≤ m := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm m,Nat.pow_mul]
  exact Nat.pow_le_pow_left h m

theorem first_suffix (h : B^k ≤ R) (m : ℕ) :
    first R B k m + suffix R B k m = m :=
  Nat.sub_add_cancel (suffix_bound h m)

theorem overhead (hr : 1 < R) (hb : 0 < B) (k m : ℕ) :
    R^(suffix R B k m) ≤ R*B^(m*k) := by
  have hp : 0 < B^(m*k) := Nat.pow_pos hb
  by_cases h : 1 < B^(m*k)
  · have hs : 0 < suffix R B k m := by
      by_contra! bad
      have eq : suffix R B k m = 0 := Nat.eq_zero_of_le_zero bad
      have z := fits hr B k m
      rw [eq,pow_zero] at z
      omega
    have small : R^(suffix R B k m-1) < B^(m*k) := Nat.pow_pred_clog_lt_self hr h
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
    exact Nat.mul_le_mul_left _ small.le
  · have eq : suffix R B k m = 0 :=
      Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by rw [pow_zero]; omega))
    rw [eq,pow_zero]
    exact Nat.mul_pos (by omega) hp

theorem split_width {X : Type} {C : Context X} {n : X → ℕ} (w : Width C n)
    (hr : 1 < R) (B k : ℕ) :
    Width C (fun x => first R B k (n x)) ∧ Width C (fun x => suffix R B k (n x)) := by
  have s := Width.clog ((w.right k).capacity B) hr
  exact ⟨w.sub s.read,s⟩

theorem scratch_bound {X : Type} (s q : X → ℕ) (x : X)
    (small : q x ≤ R^s x) : scratch R s q x ≤ 20*R^s x := by
  unfold scratch
  omega

theorem cycles_bound {X : Type} (a s q : X → ℕ) (x : X) {J : ℕ} (l k : ℕ)
    (hr : 0 < R) (hj : 0 < J) (small : q x ≤ R^s x) :
    cycles l J k R a s q x ≤ 8*layers l J k a s x*R^(a x+s x) := by
  let M := R^(a x+s x)
  let D := layers l J k a s x
  have hd : 0 < D := Nat.pow_pos hj
  have hm : 1 ≤ M := Nat.pow_pos hr
  have hx : q x ≤ M := small.trans (Nat.pow_le_pow_right hr (Nat.le_add_left ..))
  have hq : q x ≤ D*M := hx.trans (Nat.le_mul_of_pos_left _ hd)
  have inner : cost R a s q x + 3*q x + 1 ≤ 7*M := by
    have h : R^a x * q x ≤ M := by
      unfold M
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ small
    rw [cost,Nat.mul_add,← Nat.pow_add]
    change R^a x*q x + M + q x + 3*q x + 1 ≤ 7*M
    omega
  calc
    _ ≤ D*M + D*(7*M) := Nat.add_le_add hq (Nat.mul_le_mul_left D inner)
    _ = 8*D*M := by ring

theorem main_count {X : Type} {a s n : X → ℕ} (l J k R : ℕ) (x : X)
    (h : a x+s x = n x) :
    layers l J k a s x * R^(a x+s x) = (J^(k*l)*R)^n x := by
  rw [layers,depth,h,Nat.mul_pow,← Nat.pow_mul]
  congr 2
  ring

end Close.Slices
