import Submission.BOne.AllPieces
import Submission.Close.Tensor.Execute

/-! Execute a power in rank-prefix slices. The tail frequency has already
been absorbed into each fixed matrix, so the second inverse pass has
zero axes. This removes a query-by-tail traversal. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace Close.Slices
open Word3 Word3.Ram Word3.IntegerTable Word3.Denom
open BOne.Arrays BOne.Prefix

variable {A U X : Type} [Fintype A] [Fintype U] {R a b d : ℕ}

def numerator (S : Square A U A R) (x y : (Fin d → A) → ℤ) (o : Fin d → U) :=
  Kron.contract S.left S.right S.out (pad (spread S.ia d) x) (pad (spread S.ib d) y)
    (spread S.ic d o)

def result (S : Square A U A R) (x y : (Fin d → A) → ℤ) (o : Fin d → U) :=
  numerator S x y o / (S.scale:ℤ)^d

theorem result_integer (T : A → U → A → ℤ) {S : Square A U A R}
    (h : S.Valid (fun i j k => (T i j k : ℚ)))
    (x y : (Fin d → A) → ℤ) (o : Fin d → U) :
    result S x y o = Dense.evalInt T x y o :=
  recovered h (Dense.eval_cast T x y o)

def unitMap (_ _ : Unit) : ℤ := 1
def emptyIndex : Fin 0 → Unit := fun _ => ()

theorem piece_sum (S : Square A U A R)
    (x y : (Fin (a+b) → A) → ℤ) (o : Fin (a+b) → U) :
    (∑ j : Kron.Index R a, piece (j := b) S unitMap j
      (fun _ => x) (fun _ => y) o emptyIndex) = numerator S x y o := by
  let q := (Fin.appendEquiv a b (α := U)).symm o
  have e : Fin.append q.1 q.2 = o := (Fin.appendEquiv a b (α := U)).apply_symm_apply o
  have h := BOne.Prefix.split S x y q.1 q.2
  rw [e] at h
  simpa [piece, Stream.axisSum, unitMap, numerator, q] using h

variable {C : Context X} {N i j : X → ℕ}
    {x y : (t : X) → (Fin (i t + j t) → A) → ℤ}
    {o : (t : X) → Fin (N t) → Fin (i t + j t) → U}

def work (R : ℕ) (j N : X → ℕ) (t : X) := 4*N t + 13*R^j t
def cost (R : ℕ) (i j N : X → ℕ) (t : X) := R^i t * (N t + R^j t) + N t

theorem raw [Nonempty A] (S : Square A U A R) (hr : 0 < R)
    (n : NatFast C N) (a : Width C i) (b : Width C j)
    (left : Access C (fun t => i t + j t) x) (right : Access C (fun t => i t + j t) y)
    (queries : AtSeries C N (fun t => i t + j t) o)
    (cap : ∀ t, Fintype.card A ^ (i t+j t) ≤ R^j t) :
    Paid C (buffers Unit R j (fun _ => 0) N) (loaded Unit R i j (fun _ => 0) N)
      (M := N) (fun t k => numerator S (x t) (y t) (o t k)) := by
  have h : BiRead C (fun _ => 0) (fun t => i t+j t)
      (fun t (_ : Fin 0 → Unit) => x t) :=
    fun ⦃_ _ _⦄ e _ v _ hv => left e v hv
  have g : BiRead C (fun _ => 0) (fun t => i t+j t)
      (fun t (_ : Fin 0 → Unit) => y t) :=
    fun ⦃_ _ _⦄ e _ v _ hv => right e v hv
  have z : AtSeries C N (fun _ => 0) (fun _ _ => emptyIndex) := by
    intro Y E π e idx hidx
    constructor
    intro Z D ρ κ t ht
    exact Static.const D ()
  have paid := pieces S unitMap hr le_rfl n a b (.const C 0) h g queries z cap
  exact paid.replace (fun t k => piece_sum (a := i t) (b := j t) S (x t) (y t) (o t k))

theorem divide {f : X → ℤ} {p : X → ℕ} (hf : Fast C f) (hp : NatFast C p)
    (nz : ∀ t, 0 < p t) : Fast C (fun t => f t / (p t : ℤ)) := by
  refine Fast.bin hf hp .div ?_ (hf.word.of_le (fun t => Int.natAbs_ediv_le_natAbs _ _))
  intro t
  have h : (p t : ℤ) ≠ 0 := by have := nz t; omega
  simp [Op.eval, (nz t).ne']

/-- A single output vector is installed in the caller's destination, after
the signed contributions of all prefixes have been accumulated. -/
theorem all [Nonempty A] (S : Square A U A R) (hr : 0 < R)
    (n : NatFast C N) (a : Width C i) (b : Width C j)
    (left : Access C (fun t => i t + j t) x) (right : Access C (fun t => i t + j t) y)
    (queries : AtSeries C N (fun t => i t + j t) o)
    (cap : ∀ t, Fintype.card A ^ (i t+j t) ≤ R^j t) :
    Paid C (work R j N) (cost R i j N) (M := N) (fun t k => result S (x t) (y t) (o t k)) := by
  have num := raw S hr n a b left right queries cap
  have scale := (a.add b).capacity S.scale
  let f := fun t k => result S (x t) (y t) (o t k)
  have job : Paid C (fun t => N t + buffers Unit R j (fun _ => 0) N t)
      (fun t => loaded Unit R i j (fun _ => 0) N t + N t) (M := N) f := by
    refine num.use (W := N) (L := N) (g := f) n ?_
    intro Y E π emb vals
    apply paid (emb.nat n)
    intro Z D ρ step k hk
    have den := (emb.chain step).nat scale
    have h := divide (vals step k hk) den (fun _ => Nat.pow_pos S.pos)
    exact h.change (fun _ => by simp only [f, result, Nat.cast_pow])
  refine job.enlarge ?_ ?_
  · intro t
    simp only [work, buffers, volume, pow_zero, mul_one]
    omega
  · intro t
    simp [cost, loaded, volume]

theorem exactRun [Nonempty A] (T : A → U → A → ℤ) {S : Square A U A R}
    (valid : S.Valid (fun i j k => (T i j k : ℚ))) (hr : 0 < R)
    (n : NatFast C N) (a : Width C i) (b : Width C j)
    (left : Access C (fun t => i t + j t) x) (right : Access C (fun t => i t + j t) y)
    (queries : AtSeries C N (fun t => i t + j t) o)
    (cap : ∀ t, Fintype.card A ^ (i t+j t) ≤ R^j t) :
    Paid C (work R j N) (cost R i j N) (M := N)
      (fun t k => Dense.evalInt T (x t) (y t) (o t k)) :=
  (all S hr n a b left right queries cap).replace
    (fun t k => result_integer T valid (x t) (y t) (o t k))

end Close.Slices
