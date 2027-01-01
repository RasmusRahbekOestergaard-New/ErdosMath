import Submission.Close.Slices.Launch

namespace Close.Launch
open Word3.Ram

def coefficient (a b : ℕ) (p : Code) (o : Option ℕ) (u e k : ℕ) :=
  Port.setupTime a b + Port.extra o + 4 + rateFactor p.size e * ((u+6)^k+17)

def envelope (c k n t : ℕ) := c*(t+1)*(n.log2+2)^k

theorem shift (n u : ℕ) : bits (n+u) ≤ (u+6)*(n.log2+2) := by
  have hn : n+1 ≤ 2^(n.log2+1) := Nat.lt_log2_self
  have hu : u+2 < 2^(u+2) := Nat.lt_two_pow_self
  have hm := Nat.mul_le_mul hn hu.le
  rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul] at hm
  have hm' : n ≤ n*(u+2) := Nat.le_mul_of_pos_right _ (by omega)
  have h : n+u+2 < 2^(n.log2+1+(u+2)+1) := by rw [Nat.pow_succ]; omega
  have l := (Nat.log2_lt (by omega : n+u+2 ≠ 0)).2 h
  unfold bits
  rw [Nat.add_mul, Nat.mul_add u]
  omega

theorem allowed (n t u k : ℕ) :
    allowance n t u k ≤ ((u+6)^k+17)*(t+1)*(n.log2+2)^k := by
  have h := Nat.pow_le_pow_left (shift n u) k
  rw [Nat.mul_pow] at h
  have h17 : 17 ≤ 17*((t+1)*(n.log2+2)^k) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
  exact (Nat.add_le_add (Nat.mul_le_mul_left (t+1) h) h17).trans_eq (by ring)

theorem clock_le (a b : ℕ) (p : Code) (o : Option ℕ) (u e k n t j : ℕ)
    (ht : j ≤ allowance n t u k) :
    Port.time a b p o (Words.digitLimit n e) j ≤
      envelope (coefficient a b p o u e k) (k+2) n t := by
  let l := n.log2+2
  let d := Port.setupTime a b + Port.extra o + 4
  have hr : rate p.size (Words.digitLimit n e) ≤ rateFactor p.size e * l^2 :=
    (rate_bound p.size n e).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_succ _) _))
  have hd : d ≤ d*((t+1)*l^(k+2)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by unfold l; omega)))
  calc
    _ = d + rate p.size (Words.digitLimit n e) * j := by unfold Port.time d; omega
    _ ≤ d*((t+1)*l^(k+2)) + rateFactor p.size e*l^2 * (((u+6)^k+17)*(t+1)*l^k) :=
      Nat.add_le_add hd (Nat.mul_le_mul hr (ht.trans (allowed n t u k)))
    _ = _ := by unfold envelope coefficient d l; rw [Nat.pow_add]; ring

variable {X : Type} {n S : X → ℕ} {xs : X → List ℤ} {a b : ℕ}

theorem footprint (hs : Bound n S) (len : ∀ x, (xs x).length = a*n x+b) (u e : ℕ) :
    Bound n (fun x => Port.bound a b (n x) (xs x) (u+1+S x) ((n x+2)^e)) := by
  have h := size_bound n
  have c := Bound.const n
  have l : Bound n (fun x => (xs x).length) :=
    (((c a).mul h).add (c b)).of_le (fun x => (len x).le)
  have work := ((c 1).add l).add ((c (u+1)).add hs)
  exact ((((work.add h).add (c a)).add (c b)).add ((c 2).mul ((h.add (c 2)).pow e))).add (c 4)

theorem widths (hs : Bound n S) (len : ∀ x, (xs x).length = a*n x+b) (u e : ℕ) :
    ∃ v, ∀ x W, v*((n x).log2+1) ≤ W →
      0 < W ∧ Port.bound a b (n x) (xs x) (u+1+S x) ((n x+2)^e) < 2^(W-1) := by
  obtain ⟨k,hk⟩ := footprint hs len u e
  refine ⟨Words.width k,fun x W h => Words.enough ?_ h⟩
  have pos : 0 < Words.budget (n x) k := Nat.pow_pos (by omega)
  have le : Port.bound a b (n x) (xs x) (u+1+S x) ((n x+2)^e) ≤ Words.budget (n x) k := hk x
  omega

end Close.Launch
