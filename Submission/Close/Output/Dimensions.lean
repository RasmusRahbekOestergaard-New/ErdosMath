import Submission.Close.Output.Alphabet
import Submission.Close.Count.Build

/-! Actual axis lengths before and after frequency absorption.
The result table includes padding in the last segment of every header,
the dummy spare codes and the full (untransformed) tail. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Output
open Close.Color Close.Balance Close.Physical Finset

variable {P A E U V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U]
    (S : Close.Color.Layout P A E U V G O) {l J c y : ℕ}

theorem result {N : ℕ} (h : Headed S) (step : Growth S.gen J y) (hy : 0 < y)
    (n : (labels S).card ≤ N) (l c b : ℕ) (W : Type) [Fintype W] :
    Fintype.card (S.Result l J c b W) ≤
      (J^l * (N^l * y^c) + Fintype.card P^l*b) * Fintype.card W^l := by
  simp only [Close.Color.Layout.Result,Groups.Output,Fintype.card_prod,
    Ax,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (columns S h step hy n l c b)

theorem section_count {N b : ℕ} (h : Headed S) (step : Growth S.gen J y) (hy : 0 < y)
    (n : (labels S).card ≤ N) (l c : ℕ) (hb : 0 < b) :
    Fintype.card ((S.groups l J c).Segment b) ≤
      (J^l * (N^l * y^c)) / b + Fintype.card P^l := by
  have a := Segments.width (S.groups l J c).header hb
  simp only [Groups.Col,Fintype.card_coe,Ax,Fintype.card_fun,Fintype.card_fin] at a
  exact a.trans (Nat.add_le_add (Nat.div_le_div_right ((alphabet S h step hy l c).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n _))))) le_rfl)

variable {P' A' E' U' T I Q : Type}
    [AddCommGroup P'] [AddCommGroup A'] [AddCommGroup E'] [AddCommGroup U']
    [Fintype I] [Fintype Q] (B : Board P' A' E' U' T I Q)
variable {G' : Type} [AddCommGroup G'] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G' T I Q)
variable [Fintype G'] [Fintype T] [Fintype P'] [Fintype A'] [Fintype E'] [Fintype U']
variable (gen : ℕ → AddSubgroup G') 

def count := (∑ b, Fintype.card (B.Eye μ b)) / Fintype.card G' + Fintype.card B.Exceptions

theorem named : (labels (B.mark μ gen).layout).card ≤ count B μ := by
  have h := (Nat.le_div_iff_mul_le (Fintype.card_pos (α := G'))).mpr (B.orbit_bound μ)
  have he : labels (B.mark μ gen).layout = univ.image (B.name μ) := by ext; simp [labels]; rfl
  rw [he]; exact (B.names μ).trans (Nat.add_le_add h le_rfl)

end Close.Output

namespace Close.Space.Design
open Close.Output
open Close.Color Close.Physical
variable {T G : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G]
    {p a l k u g c J R R₁ R₂ : ℕ} [Fact p.Prime]
    (μ : Motion G T (Boxes (multiplicity p a)) Plane)
    (d : Design T p a) (gen : ℕ → AddSubgroup G)

theorem common_header : Headed ((d.plane μ).mark μ gen).layout := by
  let decoder := ({d.data with plan := d.order.plan} :
    Nine.Decoder (anchor p a) (inner p a) (low p a) (front p a) T (Boxes (multiplicity p a)))
  exact decoder.tiles.orbit_header μ

def letters (l J g c y : ℕ) :=
  J^l * ((Output.count (d.plane μ) μ)^l * y^(g+l+J)) + Fintype.card (anchor p a)^l*c

def segments (l J g c y : ℕ) :=
  (J^l * ((Output.count (d.plane μ) μ)^l * y^(g+l+J))) / c + Fintype.card (anchor p a)^l

variable {y : ℕ}

theorem tables (step : Growth gen J y) (hy : 0 < y) (l g c : ℕ) :
    Fintype.card (((d.plane μ).mark μ gen).layout.Result l J (g+l+J) c (tail p a)) ≤
      d.letters μ l J g c y * Fintype.card (tail p a)^l :=
  result _ (d.common_header μ gen) step hy (named (d.plane μ) μ gen) l _ c _

theorem blocks (step : Growth gen J y) (hy : 0 < y) (l g : ℕ) (hc : 0 < c) :
    Fintype.card ((((d.plane μ).mark μ gen).layout.groups l J (g+l+J)).Segment c) ≤
      d.segments μ l J g c y :=
  section_count _ (d.common_header μ gen) step hy (named (d.plane μ) μ gen) l _ hc

theorem frequency (p a l : ℕ) :
    Fintype.card (PairFreq p a l) = (2*p-1)^((624013709743000000*a)*l) ∧
    Fintype.card (LastFreq p a l) = (2*p-1)^((129639958131000000*a)*l) := by
  simp only [PairFreq,LastFreq,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Tensor.Transform.Frequencies,Tensor.Transform.Freq,← pow_mul,← pow_add]
  constructor
  · congr 1
    ring
  · trivial

theorem rank_budget {y : ℕ} (step : Growth gen J y) (hy : 0 < y) (l g c r : ℕ) :
    d.coreBudget μ gen l J g c r ≤
      max 2 (max (cap p a l) (max (d.letters μ l J g c y * Fintype.card (tail p a)^l)
        (r * (2*p-1)^((129639958131000000*a)*l)))) := by
  have hp := (Fact.out : p.Prime).one_lt
  have bank := banks (anchor p a) (inner p a) (low p a) (front p a) (tail p a)
    (high_dim hp) (colors_dim hp) l
  rw [sites_dim] at bank
  unfold coreBudget Search.mainBase
  rw [(frequency p a l).2]
  exact max_le_max le_rfl (max_le_max bank (max_le_max (d.tables μ gen step hy l g c) le_rfl))

end Close.Space.Design
