import Submission.Close.Place.Full

/-! Concrete finite address sets. The ternary tag may be below
its real-power target by a factor of 3 per slice. The row pool
already includes this factor. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Placement
open Close.Physical Close.Physical.Nine Close.Space Close.Output Close.Assign Close.Assign.Place
open Close.Histogram Close.Histogram.Rates Close.Tensor.Transform BOne.Flag Finset

variable {p a : ℕ} [Fact p.Prime]

def copies (p a : ℕ) := 512*(2*span p a+1)
instance copiesNe (p a : ℕ) : NeZero (copies p a) :=
  ⟨(Nat.mul_pos (by decide : 0 < 512) (Nat.succ_pos _)).ne'⟩

abbrev Spare (p a : ℕ) := ZMod (copies p a)
abbrev Tags (p a : ℕ) := Tag p a × Spare p a
abbrev SpaceR (p a : ℕ) := Suffix (Space.inner p a) (low p a) (front p a)
abbrev Points (p a : ℕ) := Coordinate (anchor p a) (Space.inner p a) (low p a) (front p a)
abbrev Maps (p a : ℕ) := Data (Tag p a) (Sites p a) (anchor p a) (Space.inner p a) (low p a) (front p a)
abbrev Layout (p a : ℕ) := Order (Tag p a) (Space.multiplicity p a)
abbrev Action (p a : ℕ) := Motion (Shift p a) (Tag p a) (Sites p a) Plane

theorem keys_rows (p a : ℕ) [Fact p.Prime] :
    Fintype.card (anchor p a × SpaceR p a) = cost p a 1247186875806000000 := by
  simp only [SpaceR,Suffix,anchor,Space.inner,low,front,Digits,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,← pow_add,cost]
  congr 1
  ring

theorem keys_cols (p a : ℕ) [Fact p.Prime] :
    Fintype.card (anchor p a × Space.inner p a) = cost p a 623173166063000000 := by
  simp only [anchor,Space.inner,Digits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    ← pow_add,cost]
  congr 1
  ring

theorem keys_residual (p a : ℕ) [Fact p.Prime] :
    Fintype.card (Space.inner p a × low p a) = cost p a 637045938000000000 := by
  simp only [low,Space.inner,Digits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    ← pow_add,cost]
  congr 1
  ring

theorem address_bound (p a : ℕ) [Fact p.Prime] :
    Fintype.card (Points p a) < 2^(2*span p a+1) := by
  change Fintype.card ((anchor p a × SpaceR p a) × (anchor p a × Space.inner p a)) < _
  rw [Fintype.card_prod,keys_rows,keys_cols,product]
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  unfold cost
  apply le_trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) _)
  rw [← pow_mul,span,Space.multiplicity]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ Nat.clog 2 p * (2000000000000000000*a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    _ = _ := by ring

theorem tag_factor (p a : ℕ) [Fact p.Prime] :
    cost p a 42608227600000000 ≤ Fintype.card (Tag p a) * 3^tags := by
  have h := Nat.pow_le_pow_left (piece_round p a).le tags
  rw [mul_pow,cost,← pow_mul] at h
  unfold Tag Grid; rw [Fintype.card_fun,Fintype.card_fin]
  have u : 1000000*a*tags = 42608227600000000*a := by unfold tags; ring
  rw [u] at h
  exact h

theorem supply (L : Layout p a) (h : Enough p a) :
    Resources (anchor p a) (SpaceR p a) (Space.inner p a) L.plan := by
  refine ⟨fun e t => card_pos.mp ((required_pos p a e).trans_le (Rates.supply L t h e)),
    ?_,?_,fun e t x hx => Rates.spread L t h e hx⟩
  · intro t
    rw [keys_rows]
    calc
      _ = cost p a 42608227600000000 * cost p a 1204578648206000000 := (product p a 42608227600000000 1204578648206000000).symm
      _ ≤ _ := by
        apply le_trans (Nat.mul_le_mul_right _ (tag_factor p a))
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Rates.supply L t h .row)
  · intro t
    rw [keys_cols]
    exact Rates.supply L t h .col

end Close.Placement
