import Submission.Face.Rows

/-! Semantic correctness of signed correction for one target. A point
index can encode an entire block product, orbit and designated label. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open scoped Classical
namespace Face.Rows

variable {I E : Type*} [Fintype I] [Fintype E]

def hits (v : I) (ok : I → E → Prop) : Finset (I × E) :=
  (Finset.univ.erase v ×ˢ Finset.univ).filter (fun q => ok q.1 q.2)

@[simp] theorem mem_hits {v : I} {ok : I → E → Prop} {q : I × E} :
    q ∈ hits v ok ↔ q.1 ≠ v ∧ ok q.1 q.2 := by
  simp [hits]

/-- Negative kernel coefficients, arbitrary signed source weights and
arbitrary numbers of zero terms are all allowed. -/
theorem signed_cancel (v : I) (K : I → ℤ) (hv : K v = 1)
    (f : I → E → ℤ) (ok : I → E → Prop) (amount : I × E → ℤ)
    (he : ∀ i j, (if ok i j then amount (i,j) else 0) = K i * f i j) :
    (∑ i, K i * ∑ j, f i j) - (∑ q ∈ hits v ok, amount q) = ∑ j, f v j := by
  have hsum : (∑ q ∈ hits v ok, amount q) =
      ∑ i ∈ Finset.univ.erase v, K i * ∑ j, f i j := by
    unfold hits
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact he i j
  rw [hsum, ← Finset.sum_erase_add Finset.univ
    (fun i => K i * ∑ j, f i j) (Finset.mem_univ v), hv, one_mul]
  abel

/-- The two inverse identities are obligations of a concrete physical layout.
A list of raw key matches must be filtered before using this result. -/
theorem reindex {R : Type*} (accepted : Finset R) (wanted : Finset (I × E))
    (read : R → I × E) (write : I × E → R)
    (valid : ∀ r ∈ accepted, read r ∈ wanted)
    (covered : ∀ q ∈ wanted, write q ∈ accepted)
    (unique : ∀ r ∈ accepted, write (read r) = r)
    (complete : ∀ q ∈ wanted, read (write q) = q)
    (amount : I × E → ℤ) :
    ∑ r ∈ accepted, amount (read r) = ∑ q ∈ wanted, amount q := by
  exact Finset.sum_bij' (fun r _ => read r) (fun q _ => write q)
    valid covered unique complete (fun _ _ => rfl)

namespace Table
variable {H U W : Type*} [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup U] [AddCommGroup W]
variable (L : Table (H × E) U W)

abbrev Row (H E U : Type*) := (H × E) × U

/-- Equation (1) in Main.md, with both colors tested before any shifts. -/
def answer (z : H × E) (y : H) : ℤ :=
  ∑ j : E, if L.original z (z - (y,j)) (y,j)
    then L.a (z - (y,j)) * L.b (y,j) else 0

def entry (z : H × E) (r : Row H E U) (y : H) (j : E) : ℤ :=
  if L.pass z (r.1 - (y,j)) (y,j) r.2
    then L.a (r.1 - (y,j)) * L.b (y,j) else 0

theorem read_origin (z : H × E) (y : H) :
    ∑ j, L.entry z (z,L.targetU z) y j = L.answer z y := by
  unfold answer
  apply Finset.sum_congr rfl
  intro j _
  have he := L.origin (sub_add_cancel z (y,j))
  simp only [entry,he]

variable (r : I → Row H E U) (y : I → H) (K : I → ℤ)
    (l view : I → Row H E U)

/-- The coefficient read from the mixed table. -/
def mixed (v : I) : ℤ :=
  ∑ i, K i * ∑ j, L.entry (r v).1 (r i) (y i) j

/-- The two sides of the join are separate keys. The position of the
supplier is reconstructed only in this specification of a decoded hit. -/
def matchKey (v i : I) (j : E) : Prop :=
  K i ≠ 0 ∧ L.leftKey ((r i).1 - (y i,j)) (l i) =
    L.rightKey (r v).1 (y i,j) (view i)

def charge (q : I × E) : ℤ :=
  K q.1 * (L.a ((r q.1).1 - (y q.1,q.2)) * L.b (y q.1,q.2))

theorem decode_key (split : ∀ i, l i + view i = r i) (v i : I) (j : E) :
    L.matchKey r y K l view v i j ↔ K i ≠ 0 ∧
      L.pass (r v).1 ((r i).1 - (y i,j)) (y i,j) (r i).2 := by
  unfold matchKey
  rw [join_iff,split,sub_add_cancel]
  simp

/-- Only the receiver is erased. Other points with exactly the same z
are included in hits, even when the tail shift has no effect. -/
theorem correct (v : I) (hv : K v = 1)
    (recv : (r v).2 = L.targetU (r v).1)
    (split : ∀ i, l i + view i = r i) :
    L.mixed r y K v -
      (∑ q ∈ hits v (L.matchKey r y K l view v), L.charge r y K q) =
      L.answer (r v).1 (y v) := by
  let f (i : I) := L.entry (r v).1 (r i) (y i)
  have h (i : I) (j : E) :
      (if L.matchKey r y K l view v i j then L.charge r y K (i,j) else 0) = K i * f i j := by
    rw [L.decode_key r y K l view split]
    by_cases hk : K i = 0
    · simp [hk]
    · simp [hk,charge,f,entry,mul_ite]
  have h0 : r v = ((r v).1,L.targetU (r v).1) := Prod.ext rfl recv
  refine (signed_cancel v K hv f _ _ h).trans ?_
  have he : f v = L.entry (r v).1 ((r v).1,L.targetU (r v).1) (y v) :=
    congrArg (fun row => L.entry (r v).1 row (y v)) h0
  rw [he,read_origin]

end Table
end Face.Rows
