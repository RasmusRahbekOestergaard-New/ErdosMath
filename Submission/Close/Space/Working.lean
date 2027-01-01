import Submission.Close.Space.Stamps

/-! Add the two search regions (including both copies of each
candidate buffer) to the native space envelope. No bound on the
ranks is needed for this result. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Close.Choose Close.Choose.Dispatch Close.Tensor.Transform
open EndStatement

def searchScale (a b R₁ R₂ : ℕ) := (2*a+2*b)+(4+151*R₁+75*R₂)

theorem search_memory {n m k i j t : ℕ} (a b R₁ R₂ : ℕ) (d : m*k ≤ n.log2)
    (h : i^(m*k) ≤ t) (e : j^(m*k) ≤ t) :
    Coordinates.backSpace R₂ j k b id m + Coordinates.frontSpace R₁ i k a id m ≤
    Launch.envelope (searchScale a b R₁ R₂) 2 n t := by
  let L := n.log2+2
  have pl : 1 ≤ L := by unfold L; omega
  have big : 1 ≤ L^2 := Nat.one_le_pow _ _ pl
  have small : m*k ≤ L^2 := (show m*k ≤ L from by unfold L; omega).trans
    (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ pl)
  have x : (2*a+2*b)*(m*k) ≤ (2*a+2*b)*(t+1)*L^2 :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.succ_pos t)) small
  have y : 4+151*R₁*i^(m*k)+75*R₂*j^(m*k) ≤ (4+151*R₁+75*R₂)*(t+1)*L^2 := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ big)
    rw [add_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos t))
      (Nat.mul_le_mul_left _ (h.trans (Nat.le_succ _))))
      (Nat.mul_le_mul_left _ (e.trans (Nat.le_succ _)))
  apply le_trans _ ((Nat.add_le_add x y).trans_eq (by
    simp only [Launch.envelope,searchScale,L,add_mul]))
  unfold Coordinates.backSpace Coordinates.frontSpace BOne.MenuCode.jobSpace BOne.MenuCode.pickSpace
    Coordinates.frontScratch Coordinates.backScratch span Score.window
  simp only [id_eq]
  apply le_of_eq
  ring

namespace Design
variable {T G : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G]
    {p a l k u g c J R R₁ R₂ : ℕ} [Fact p.Prime]
    (μ : Motion G T (Boxes (multiplicity p a)) Plane)
    (d : Design T p a) (gen : ℕ → AddSubgroup G)

def region (J R R₁ R₂ : ℕ) (x : Input p a l k u) :=
  Dispatch.space (d.book μ gen l J) (tail p a) p (fDim a l) (tDim a l) k R R₁ R₂ x.m

def computation (g J R R₁ R₂ : ℕ) (x : Input p a l k u) :=
  Dispatch.time (d.book μ gen l J) (tail p a) p (fDim a l) (tDim a l) g k R R₁ R₂ x.m

def factor (l R R₁ R₂ : ℕ) (code : Launch.Binary) :=
  scale (slope (anchor p a) (inner p a) (low p a) (front p a) (tail p a)
    ((d.plane μ).Side μ) l) R (fixed code) + searchScale (fDim a l) (tDim a l) R₁ R₂

theorem memory (big : 1000000 ≤ p.log2) (layers : Layers p a J) (base : Base p a l k)
    (code : Launch.Binary) (R R₁ R₂ : ℕ) (x : Input p a l k u) :
    code.space x.words (d.region μ gen J R R₁ R₂ x) ≤
      Launch.envelope (d.factor μ l R R₁ R₂ code) 2 x.size
        (peak (anchor p a) (inner p a) (low p a) l (limit p a) (x.m*k)) := by
  have hp := (Fact.out : p.Prime).one_lt
  have z := words ((d.plane μ).Side μ) x code R base (high_dim hp) (colors_dim hp)
    (d.side μ hp big)
  have m := widths layers l
  have t : cap p a l ^ (x.m*k) =
      peak (anchor p a) (inner p a) (low p a) l (limit p a) (x.m*k) := by
    rw [cap,peak,sites_dim,← pow_mul]
  have v := search_memory (fDim a l) (tDim a l) R₁ R₂ (depth_le x base)
    ((Nat.pow_le_pow_left m.1 _).trans_eq t) ((Nat.pow_le_pow_left m.2 _).trans_eq t)
  apply le_trans _ ((Nat.add_le_add z v).trans_eq (by
    simp only [Launch.envelope,factor,add_mul]))
  unfold region Dispatch.space Launch.Binary.space
  apply le_of_eq
  simp only [add_assoc] <;> rfl

def Fits (l k u J g R R₁ R₂ : ℕ) :=
  ∃ (code : Launch.Binary) (C : ℕ → ℕ), BigO C target ∧
    ∀ x : Input p a l k u, code.space x.words (d.region μ gen J R R₁ R₂ x) ≤ C x.size ∧
      code.Computes x.size x.words (d.region μ gen J R R₁ R₂ x)
        (d.computation μ gen g J R R₁ R₂ x) (Marking.answerAt x.L)

theorem account (big : 1000000 ≤ p.log2) (layers : Layers p a J) (base : Base p a l k)
    (job : d.Selected μ gen l k u J g R R₁ R₂) : d.Fits μ gen l k u J g R R₁ R₂ := by
  obtain ⟨code,run⟩ := job
  obtain ⟨C,h,est⟩ := Launch.time_bound strict.2.2 strict.1 strict.2.1
    (d.factor μ l R R₁ R₂ code) 2 1
  refine ⟨code,C,h,fun x => ⟨(d.memory μ gen big layers base code R R₁ R₂ x).trans
    (est x.size _ ?_),run x⟩⟩
  rw [power,Nat.cast_one,one_mul]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right (by norm_num)) strict.1

theorem selected_space (big : 1000000 ≤ p.log2) (layers : Layers p a J) (base : Base p a l k)
    (hj : 0 < J) (hc : 0 < c) (hg : 0 < g) :
    ∃ R R₁ R₂, 1 < R ∧ 1 < R₁ ∧ 1 < R₂ ∧ ∀ u, d.Fits μ gen l k u J g R R₁ R₂ := by
  obtain ⟨R,R₁,R₂,hr,hf,ht,run⟩ := d.selected μ gen base hj hc hg
  exact ⟨_,_,_,hr,hf,ht,fun u => d.account μ gen big layers base (run u)⟩

end Design
end Close.Space
