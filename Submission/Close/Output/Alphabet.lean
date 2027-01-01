import Submission.Close.Output.Cosets

/-! Count the joint alphabet of all balanced layer patterns. A header
is recovered from an orbit name and adds no factor to the number of
occupied columns. The segment bound accounts for uneven fibers. -/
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

def labels := univ.image S.orbit

def Headed := ∀ x z, S.orbit x = S.orbit z → head (S.key x) = head (S.key z)

def labelOf (x : V) : ↥(labels S) := ⟨S.orbit x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem witness (i : ↥(labels S)) : ∃ x, S.orbit x = i.val := by
  obtain ⟨x,_,h⟩ := mem_image.mp i.property
  exact ⟨x,h⟩

def header (i : ↥(labels S)) := head (S.key (witness S i).choose)

theorem header_eq (h : Headed S) (x : V) : header S (labelOf S x) = head (S.key x) :=
  h _ x (witness S (labelOf S x)).choose_spec

abbrev Index (l J c : ℕ) := Σ m : Mode l J c,
  Ax l ↥(labels S) × ((i : Fin l) → ↥(parts S.gen (m.val i).val))

def decode (z : Index S l J c) : Mode l J c × Ax l P × Ax l (O × Finset G) :=
  (z.1,fun i => header S (z.2.1 i),fun i => ((z.2.1 i).val,(z.2.2 i).val))

def ticket (m : Mode l J c) (x : Ax l V) : Index S l J c :=
  ⟨m,labelOf S ∘ x,fun i => member S.gen (m.val i).val (S.label (x i))⟩

theorem decode_ticket (h : Headed S) (m : Mode l J c) (x : Ax l V) :
    decode S (ticket S m x) = (S.groups l J c).tag m x :=
  Prod.ext rfl (Prod.ext (funext fun i => header_eq S h (x i)) rfl)

theorem fits (h : Headed S) (l J c : ℕ) :
    (S.groups l J c).alphabet.card ≤ Fintype.card (Index S l J c) := by
  have e : (S.groups l J c).alphabet ⊆
      (univ : Finset (Index S l J c)).image (decode S) := by
    intro t a
    simp only [Groups.alphabet,Finset.mem_image] at a
    obtain ⟨⟨m,x⟩,_,rfl⟩ := a
    exact mem_image.mpr ⟨ticket S m x,mem_univ _,decode_ticket S h m x⟩
  exact (card_le_card e).trans (card_image_le.trans (le_of_eq card_univ))

theorem modes_bound (l J c : ℕ) : Fintype.card (Mode l J c) ≤ J^l := by
  unfold Mode; rw [Fintype.card_coe]
  apply le_trans (card_le_univ _)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem alphabet (h : Headed S) (step : Growth S.gen J y) (hy : 0 < y) (l c : ℕ) :
    (S.groups l J c).alphabet.card ≤ J^l * ((labels S).card^l * y^c) := by
  apply (fits S h _ _ _).trans
  unfold Index; rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _m : Mode l J c, (labels S).card^l * y^c := by
      refine sum_le_sum fun m _ => ?_
      simp only [Fintype.card_prod,Ax,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
        Fintype.card_pi,prod_const,card_univ]
      exact Nat.mul_le_mul_left _ (pattern_bound S.gen step hy m)
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (modes_bound l J c)

theorem columns {N : ℕ} (h : Headed S) (step : Growth S.gen J y) (hy : 0 < y)
    (n : (labels S).card ≤ N) (l c b : ℕ) :
    Fintype.card ((S.groups l J c).Segment b) * b ≤
      J^l * (N^l * y^c) + Fintype.card P^l*b := by
  apply (Groups.count (S.groups l J c) (B := b)).trans
  unfold Ax; rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.add_le_add ((alphabet S h step hy l c).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n _)))) le_rfl

end Close.Output
