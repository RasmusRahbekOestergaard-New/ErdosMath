import Submission.Close.Screen.Volume
import Submission.Close.Output.Prepare

/-! Four physical estimates suffice. The allowed number of uncovered
points is already included in the two unweighted counts. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Flags Close.Flags.Kind Close.Output
open BOne.Flag Finset
namespace Design
variable {T : Type} [AddCommGroup T] [Fintype T]
    {p a l s : ℕ} [Fact p.Prime]
    (μ : Motion (Shift p a) T (Boxes (multiplicity p a)) Plane) (d : Design T p a)

def discount (p a : ℕ) := cost p a 907000000000

structure PhysicalCosts : Prop where
  left : Flags.sum (d.plane μ) μ Kind.holes ≤ cost p a 920000000000000000
  right : Flags.sum (d.plane μ) μ Kind.views ≤ cost p a 1870360948910000000
  supply : Screen.Sieve (d.plane μ) (discount p a)
  collision : Screen.count (d.plane μ) μ ≤ cost p a 1800000000000000000

theorem spare (h : d.PhysicalCosts μ) :
    Fintype.card (d.plane μ).Exceptions ≤ cost p a 920000000000000000 := by
  have e := h.left
  rw [Flags.raw_holes] at e
  exact (Nat.le_add_left ..).trans e

theorem raw_views (h : d.PhysicalCosts μ) :
    (∑ b, Fintype.card ((d.plane μ).Eye μ b)) ≤ cost p a 1870360948910000000 := by
  have e := h.right
  rw [Flags.raw_views] at e
  exact (Nat.le_add_right ..).trans e

theorem filtered (ha : 0 < a) (h : d.PhysicalCosts μ) :
    Flags.sum (d.plane μ) μ Kind.qualified ≤ cost p a 1870360041910000001 := by
  have e := (Screen.visits (d.plane μ) μ h.supply).trans (d.raw_views μ h)
  have m : 0 < discount p a := pow_pos (Fact.out : p.Prime).pos _
  have b : (∑ i, Screen.kept (d.plane μ) μ i) ≤ cost p a 1870360041910000000 := by
    refine Nat.le_of_mul_le_mul_right ?_ m
    rw [discount,product]
    exact e
  rw [Screen.test_total]
  exact (Nat.add_le_add b ((d.spare μ h).trans (raise a
      (by decide : 920000000000000000 ≤ 1870360041910000000)))).trans
    (twice ha (by decide))

theorem expanded (ha : 0 < a) (h : d.PhysicalCosts μ) :
    Flags.sum (d.plane μ) μ Kind.joint ≤ cost p a 2247186875946000000 := by
  have e := Screen.full (d.plane μ) μ h.supply
  have names : Fintype.card (Shift p a) ≤ cost p a 376826833937000000 := by
    unfold Shift Grid; rw [Fintype.card_fun,Fintype.card_fin]
    exact many_upper p a height
  have letters := (Screen.scan (d.plane μ) μ).trans (d.raw_views μ h)
  have z := e.trans (Nat.mul_le_mul names letters)
  have m : 0 < discount p a := pow_pos (Fact.out : p.Prime).pos _
  rw [Screen.across]
  apply le_trans _ (twice (i := 2247186875847000000) ha (by decide))
  refine Nat.add_le_add ?_ ((d.spare μ h).trans (raise a (by decide)))
  refine Nat.le_of_mul_le_mul_right ?_ m
  rw [discount,product]
  rw [product] at z
  exact z

theorem counts (hp : Wide p) (ha : 0 < a) (h : d.PhysicalCosts μ) :
    d.Counts μ boundary := by
  refine ⟨?_,h.left,h.right,?_,?_,d.expanded μ ha h,chosen_cut hp ha⟩
  · have e := Screen.names (d.plane μ) μ
    rw [← Flags.raw_holes] at e
    exact (e.trans h.left).trans (raise a (by decide : 920000000000000000 ≤ 1814636113500000000))
  · exact (d.filtered μ ha h).trans (raise a (by decide))
  · apply (Screen.collision (d.plane μ) μ).trans
    apply le_trans _ (twice (i := 1870360041910000001) ha (by decide))
    exact Nat.add_le_add (d.filtered μ ha h) (h.collision.trans (raise a (by decide)))

end Design
end Close.Space
