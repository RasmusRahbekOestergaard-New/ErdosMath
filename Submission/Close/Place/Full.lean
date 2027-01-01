import Submission.Close.Place.Equal

/-! The realized board is surjective on the entire key space.
Consequently no exceptional singleton records are needed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

open Close.Color
namespace Place

variable {G T I K P A E U : Type}
    [AddCommGroup T] [AddCommGroup K] [AddCommGroup G] [Fintype G] [Fintype T] [Fintype I] [Fintype K]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    (L : Plan T I) (μ : Motion G T I Plane) (q : Data T I P A E U)
    (d : K → Coordinate P A E U)
variable [Fintype P] [Fintype A] [Fintype E] [Fintype U]

def Covered := ∀ c, ∃ k, c - d k ∈ reach L q

private theorem witness {R Q : Type} [Fintype R] [Fintype Q] [AddCommGroup R] [AddCommGroup Q] (B : Board P A E U R I Q) (x : Atom P A E U) (z : Word R I Q) (ok : B.valid z) (eq : B.index z = x) : B.covered x := ⟨z,mem_filter.mpr ⟨mem_univ _,ok,eq⟩⟩
private theorem unpackImage {R V Y Z : Type} [Fintype R] [Fintype Y] [Fintype Z]
    {s b : R → Finset V} {f : R → V → Y} {g : R → V → Z} {z : Y × Z}
    (h : z ∈ Estimate.image s b f g) :
    ∃ t, (∃ x ∈ s t, f t x = z.1) ∧ (∃ x ∈ b t, g t x = z.2) :=
  (mem_filter.mp h).2
theorem full (h : Covered L q d) (x : Atom P A E U) : (board L μ q d).covered x := by
  obtain ⟨k,mem⟩ := h (pack.symm x)
  obtain ⟨t,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := unpackImage (s := Part.row.pool L) (b := Part.col.pool L) (f := row q) (g := col q) mem
  have he : (row q t a,col q t b) = pack.symm x - d k := Prod.ext ea eb
  have v := decodes L μ q d t k ha hb
  refine witness (board L μ q d) x ((t,k),put L a b t) v.1 ?_
  rw [v.2,he,sub_add_cancel,Equiv.apply_symm_apply]

structure Complete : Prop where
  zero : Fintype.card (board L μ q d).Exceptions = 0
  cost : Fintype.card (A × E) * Screen.count (board L μ q d) (lift K μ) ≤
    8 * Fintype.card G * Fintype.card (Word (T × K) I Plane)

theorem Complete.natCost (u : Complete L μ q d) :
    Fintype.card (A × E) * Screen.count (board L μ q d) (lift K μ) ≤
    8 * Fintype.card G * Nat.card (Word (T × K) I Plane) := by
  rw [Nat.card_eq_fintype_card]; exact u.cost

theorem complete (h : Good L μ position q) (u : Covered L q d) : Complete L μ q d := by
  refine ⟨(board L μ q d).empty_exceptions (full L μ q d u),?_⟩
  rw [collision,Fintype.card_congr (shuffle T I K),Fintype.card_prod (α := K) (β := Word T I Plane)]
  calc
    _ = Fintype.card K * (Fintype.card (A × E) * incidents L μ position q) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ h.extra).trans_eq (by ring)

theorem construct {p j : ℕ} [Fact p.Prime] [Module (ZMod p) P]
    (hp : 10 ≤ p) (w : Resources P (Suffix A E U) A L)
    (hj : Fintype.card (Coordinate P A E U) < 2^j) (hk : Fintype.card K = 512*j) :
    ∃ (v : Data T I P A E U) (f : K → Coordinate P A E U), Complete L μ v f := by
  obtain ⟨v,hv⟩ := Assign.choose L μ position hp w onto
  obtain ⟨f,hf⟩ := Draw.translates (reach L v) hv.dense hj hk
  exact ⟨v,f,complete L μ v f hv hf⟩

end Place
end Close.Assign
