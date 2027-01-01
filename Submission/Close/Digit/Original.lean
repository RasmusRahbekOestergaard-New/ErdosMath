import Submission.Close.Digit.Complement
import Submission.Close.Slices.Decision

/-! Translate an instance of the unchanged official decision problem.
Take two extra powers to bound the common shift, even for n = 0
and κ = 0. No assumption of distinct input values is made. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Word3.Carry Finset
namespace Digit

variable {p τ b n d : ℕ} [Fact p.Prime]

variable {κ q k : ℕ}

def power (κ : ℕ) := κ+2

theorem power_pos (κ : ℕ) : 1 ≤ power κ := Nat.succ_pos _

def length (p q k κ n : ℕ) := Length.digits (power κ) q (Length.depth p q k n)

theorem covers (hp : Length.Wide p (power κ)) (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    n^κ ≤ shift p (length p q k κ n) := by
  have h := Length.values hp hq hk n
  have w : 3*n^κ ≤ (n+2)^power κ := by
    rw [power,pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by rw [pow_two]; nlinarith)
  have e := triple p (length p q k κ n)
  change (n+2)^power κ < Length.radix p ^ (length p q k κ n+1) at h
  unfold top at e
  omega

variable (u : Launch.Instance κ)

def raw (p q k : ℕ) (i : Fin u.n) :=
  shifted (shift p (length p q k κ u.n)) (u.x i)

theorem limit (i : Fin u.n) : (u.x i).natAbs ≤ u.n^κ :=
  u.limit _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem raw_eq (hp : Length.Wide p (power κ)) (hq : 0 < q) (hk : 0 < k) (i : Fin u.n) :
    (raw u p q k i:ℤ) = u.x i + shift p (length p q k κ u.n) :=
  shifted_eq ((limit u i).trans (covers hp hq hk _))

theorem raw_le (hp : Length.Wide p (power κ)) (hq : 0 < q) (hk : 0 < k) (i : Fin u.n) :
    raw u p q k i ≤ top p (length p q k κ u.n) := by
  rw [← triple]
  exact (shifted_bound ((limit u i).trans (covers hp hq hk _))).trans (Nat.mul_le_mul_right _ (by decide))

def code (p q k : ℕ) (i : Fin u.n) := encode p (length p q k κ u.n+1) (raw u p q k i)

theorem true_iff (hp : Length.Wide p (power κ)) (hq : 0 < q) (hk : 0 < k) (i j l : Fin u.n) :
    (∃ a, code u p q k i + code u p q k j + code u p q k l =
      aim p (a : Carry.Pattern (length p q k κ u.n))) ↔
      u.x i + u.x j + u.x l = 0 := by
  unfold code
  simp_rw [fun t => three_iff hp t (raw_le u hp hq hk i) (raw_le u hp hq hk j) (raw_le u hp hq hk l)]
  have h := raw_eq u hp hq hk i
  have h' := raw_eq u hp hq hk j
  have h'' := raw_eq u hp hq hk l
  have t := triple p (length p q k κ u.n)
  constructor
  · rintro ⟨_,e,_⟩
    omega
  · intro e
    exact ⟨_,by omega,rfl⟩

end Digit
end Close.Outer
