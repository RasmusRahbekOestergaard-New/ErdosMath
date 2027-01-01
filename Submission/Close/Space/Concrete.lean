import Submission.Close.Space.Dimensions

/-! Uniform space bound for the complete eight-column color-table
machine. The sample size is the full position volume. This theorem
does not reidentify that size with an unpadded integer input length. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Finset
open EndStatement Close.Color.Marking

structure Design (T : Type) (p a : ℕ) where
  order : Order T (multiplicity p a)
  data : Nine.Decoder (anchor p a) (inner p a) (low p a) (front p a) T (Boxes (multiplicity p a))

abbrev Input (p a l k u : ℕ) [NeZero p] :=
  Sample l k u (anchor p a) (inner p a) (low p a) (front p a) (tail p a)

abbrev Base (p a l k : ℕ) [NeZero p] :=
  1 < Fintype.card (Color.Site l (anchor p a) (inner p a) (low p a))^k

scoped instance (priority := high) boxEq {c : ℕ} : DecidableEq (Boxes c) := Classical.typeDecidableEq _
scoped instance (priority := high) planeEq : DecidableEq Plane := Classical.typeDecidableEq _

namespace Design
variable {T G : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G]
    {p a l k u g b J R : ℕ} [NeZero p]
    (μ : Motion G T (Boxes (multiplicity p a)) Plane)
    (d : Design T p a) (gen : ℕ → AddSubgroup G)

abbrev plane := ({d.data with plan := d.order.plan} :
  Nine.Decoder (anchor p a) (inner p a) (low p a) (front p a) T (Boxes (multiplicity p a))).board μ

theorem side (hp : 1 < p) (big : 1000000 ≤ p.log2) (t : (d.plane μ).Mode G) :
    Fintype.card ((d.plane μ).Side μ t) ≤ limit p a := by
  have aux := Capacity.side (N := 623174073103 * multiplicity p a) (P := anchor p a) (A := inner p a) (E := low p a) (U := front p a) (d.plane μ) μ (fun z => (d.order.source_slots z).le) t
  exact aux.trans (binary hp big)

def area (R : ℕ) (x : Input p a l k u) :=
  Marking.storage l (anchor p a) (inner p a) (low p a) (front p a) (tail p a)
    (Strips l ((d.plane μ).Side μ)) R k x.m

theorem bound (hp : 1 < p) (big : 1000000 ≤ p.log2) (base : Base p a l k)
    (code : Launch.Binary) (R u : ℕ) :
    ∃ C : ℕ → ℕ, BigO C target ∧ ∀ x : Input p a l k u,
      code.space x.words (d.area μ R x) ≤ C x.size := by
  let v := slope (anchor p a) (inner p a) (low p a) (front p a) (tail p a)
    ((d.plane μ).Side μ) l
  obtain ⟨C,h,est⟩ := Launch.time_bound strict.2.2 strict.1 strict.2.1
    (scale v R (fixed code)) 2 1
  refine ⟨C,h,fun x => ?_⟩
  apply le_trans (words ((d.plane μ).Side μ) x code R base (high_dim hp) (colors_dim hp)
    (d.side μ hp big))
  apply est
  rw [power,Nat.cast_one,one_mul]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right (by norm_num)) strict.1

def cycles (J g R : ℕ) (x : Input p a l k u) :=
  bill (((d.plane μ).total μ gen J).sheet l) g R k x.m x.L

def Solves (l k u J g R : ℕ) :=
  ∃ (code : Launch.Binary) (C : ℕ → ℕ), BigO C target ∧
    ∀ x : Input p a l k u, code.space x.words (d.area μ R x) ≤ C x.size ∧
      code.Computes x.size x.words (d.area μ R x) (d.cycles μ gen J g R x) (answerAt x.L)

theorem wrap (hp : 1 < p) (big : 1000000 ≤ p.log2) (base : Base p a l k)
    (run : Program (((d.plane μ).total μ gen J).sheet l) g R k u (tail p a)) :
    d.Solves μ gen l k u J g R := by
  obtain ⟨code,h⟩ := run
  obtain ⟨C,z,bound⟩ := d.bound μ hp big base code R u
  exact ⟨code,C,z,fun x => ⟨bound x,h x⟩⟩

theorem complete (hp : 1 < p) (big : 1000000 ≤ p.log2) (base : Base p a l k)
    (hj : 0 < J) (pos : 0 < b) (hg : 0 < g) :
    ∃ r, 1 < r ∧ ∀ u, d.Solves μ gen l k u J g r := by
  apply Exists.imp (p := fun r => 1 < r ∧ ∀ u, Program (((d.plane μ).total μ gen J).sheet l) g r k u (tail p a))
  · rintro r ⟨hr,h⟩; exact ⟨hr,fun u => d.wrap μ gen hp big base (h u)⟩
  exact Board.compiled (P := anchor p a) (A := inner p a) (p := p) (e := 376826833937000000*a) (t := 247186875806000000*a) (l := l) (k := k) (w := 129639958131000000*a) μ gen
    (d.plane μ) hj pos hg base

end Design
end Close.Space
