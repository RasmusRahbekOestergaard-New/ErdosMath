import Rudin.Continuum.Boxes

/-!
# Blocks of piece sections

A block of links of a piece of the chart of a section `U` is again a section. In the
coordinates of `U` it is `(u, v) × C` (or `(v, u) × C`), with its two ends over `u` and `v`.
`exists_block` gives such a block with ends near two given positions and heights near a given
height: these are the small sections used in Lemma 3.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section block

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)

/-- The block of links `l₁, …, l₂` of a piece of the chart of `U`. -/
def blockSection (l₁ l₂ : ℕ) (h1 : pc.c ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ + 1 ≤ pc.e) :
    Section Q where
  k := U.k + d
  i := l₁
  j := l₂
  one_le_i := le_trans (pieceSection U h).one_le_i h1
  i_le_j := h12
  j_lt := by
    have := (pieceSection U h).j_lt
    have hce := h.run.1
    change pc.e - 1 + 1 < (Q.Γ (U.k + d)).len at this
    change l₂ + 1 < (Q.Γ (U.k + d)).len
    omega
  nobad m hm1 hm2 := (pieceSection U h).nobad m (le_trans h1 hm1) (by
    change m ≤ pc.e - 1; omega)

variable {l₁ l₂ : ℕ} (h1 : pc.c ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ + 1 ≤ pc.e)

theorem block_heights {y : ℝ} :
    y ∈ heights (blockSection U h l₁ l₂ h1 h12 h2) ↔ y ∈ heights (pieceSection U h) := by
  show ((l₁ : ℝ), y) ∈ Islice _ ((pieceSection U h).k + 1) ↔ _
  refine mem_Islice_iff (pieceSection U h) ?_
  rw [pieceSection_i, pieceSection_j]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast (show l₁ ≤ pc.e by omega)⟩

theorem block_point {x y : ℝ} (hx : x ∈ Icc (l₁ : ℝ) (l₂ + 1))
    (hy : y ∈ heights (blockSection U h l₁ l₂ h1 h12 h2)) :
    (stage (blockSection U h l₁ l₂ h1 h12 h2).k).φ (x, y) =
        (stage U.k).φ (pc.hor x, pc.hgt y) ∧ pc.hgt y ∈ heights U := by
  have hc : (pc.c : ℝ) ≤ l₁ := by exact_mod_cast h1
  have he : (l₂ : ℝ) + 1 ≤ pc.e := by exact_mod_cast h2
  exact pieceSection_point U h ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ((block_heights U h h1 h12 h2).1 hy)

end block

theorem _root_.Erdos910.Rudin.Chains.IsPiece.hor_image_Ioo {s d a b : ℕ} {pc : Piece}
    (h : IsPiece (base planeHomeomorph) s d a b pc) {u v : ℝ} (huv : u < v) :
    pc.hor '' Ioo u v = Ioo (min (pc.hor u) (pc.hor v)) (max (pc.hor u) (pc.hor v)) := by
  have hP := h.P_pos
  rcases h.sign with hσ | hσ
  · have hmono : ∀ x y, x < y → pc.hor x < pc.hor y := fun x y hxy => by
      simp only [Piece.hor, hσ, one_mul]; gcongr
    rw [min_eq_left (hmono u v huv).le, max_eq_right (hmono u v huv).le]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hmono _ _ hx.1, hmono _ _ hx.2⟩
    · intro ht
      refine ⟨(t - pc.α) * pc.P, ⟨?_, ?_⟩, by simp only [Piece.hor, hσ]; field_simp; ring⟩
      · have := ht.1; simp only [Piece.hor, hσ, one_mul] at this
        exact (div_lt_iff₀ hP).1 (by linarith)
      · have := ht.2; simp only [Piece.hor, hσ, one_mul] at this
        exact (lt_div_iff₀ hP).1 (by linarith)
  · have hmono : ∀ x y, x < y → pc.hor y < pc.hor x := fun x y hxy => by
      simp only [Piece.hor, hσ, neg_mul, one_mul, neg_div]; gcongr
    rw [min_eq_right (hmono u v huv).le, max_eq_left (hmono u v huv).le]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hmono _ _ hx.2, hmono _ _ hx.1⟩
    · intro ht
      refine ⟨(pc.α - t) * pc.P, ⟨?_, ?_⟩, by simp only [Piece.hor, hσ]; field_simp; ring⟩
      · have := ht.2; simp only [Piece.hor, hσ, neg_mul, one_mul, neg_div] at this
        exact (div_lt_iff₀ hP).1 (by linarith)
      · have := ht.1; simp only [Piece.hor, hσ, neg_mul, one_mul, neg_div] at this
        exact (lt_div_iff₀ hP).1 (by linarith)

/-- A block of a piece section with its ends near two given positions and its heights near a
given height. It is a block of a strip of `U`. -/
theorem exists_block_strip (U : Section Q) {y₀ : ℝ} (hy₀ : y₀ ∈ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < U.j + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Section Q) (u v : ℝ) (g : ℝ → ℝ),
      ((|u - x₁| < ε ∧ |v - x₂| < ε) ∨ (|u - x₂| < ε ∧ |v - x₁| < ε)) ∧
      Continuous g ∧ y₀ ∈ g '' heights W ∧ g '' heights W ⊆ heights U ∩ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ K ⊆ heights W, (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ K) =
        (stage U.k).φ '' (Ioo (min u v) (max u v) ×ˢ (g '' K))) ∧
      (∀ t ∈ heights W, (stage W.k).φ ((W.i : ℝ), t) = (stage U.k).φ (u, g t) ∧
        (stage W.k).φ ((W.j : ℝ) + 1, t) = (stage U.k).φ (v, g t)) ∧
      ∃ Z : Section Q, Z.IsStrip U ∧ W.IsBlock Z := by
  set ε' := min ε ((x₂ - x₁) / 4)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (1 / ε') (by norm_num : (1 : ℝ) < 6)
  have hab := Section.runI U
  have hq0 := mem_carrier_of U (x := (x₁ + x₂) / 2) ⟨by linarith, by linarith⟩ hy₀
  obtain ⟨pc, hpc, hmem⟩ := exists_piece_mem U d hq0
  have h := isPiece_of_mem hab d pc hpc
  have hP := h.P_pos
  have hPε : 1 / pc.P < ε' := by
    rw [div_lt_iff₀ hP]
    have := h.scale
    rw [div_lt_iff₀ hε'] at hd
    nlinarith
  have hε'1 : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ (x₂ - x₁) / 4 := min_le_right _ _
  -- the height `y₀` comes from the piece
  have hq := hmem h
  rw [carrier_eq] at hq
  obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, he₀⟩ := hq
  rw [pieceSection_i, pieceSection_j] at hs₀
  obtain ⟨hpt, htU⟩ := pieceSection_point U h (Ioo_subset_Icc_self hs₀) ht₀
  rw [hpt] at he₀
  have hhor := hor_mem_Icc' U h (Ioo_subset_Icc_self hs₀)
  have := φ_inj_U U hhor (heights_subset_Icc U htU) ⟨by linarith, by linarith⟩
    (heights_subset_Icc U hy₀) he₀
  obtain ⟨-, hgt₀⟩ := this
  -- links near `x₁` and `x₂`
  have hb : ((U.j + 1 : ℕ) : ℝ) = U.j + 1 := cast_succ' U.j
  have near : ∀ x₀ : ℝ, x₀ ∈ Ioo (U.i : ℝ) (U.j + 1) → ∃ l : ℕ, pc.c ≤ l ∧ l + 1 ≤ pc.e ∧
      |pc.hor l - x₀| < ε' := by
    intro x₀ hx₀
    obtain ⟨s, hs, hse⟩ := h.exists_hor_eq (x₀ := x₀) (by rw [hb]; exact hx₀)
    refine ⟨⌊s⌋₊, Nat.le_floor hs.1.le, Nat.floor_lt (by linarith [hs.1, (Nat.cast_nonneg pc.c :
      (0 : ℝ) ≤ pc.c)]) |>.2 hs.2, ?_⟩
    have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg _) hs.1.le
    have hfl := Nat.floor_le hs0
    have hfl' := Nat.lt_floor_add_one s
    have : pc.hor ⌊s⌋₊ - x₀ = pc.σ * ((⌊s⌋₊ : ℝ) - s) / pc.P := by
      rw [← hse]; simp only [Piece.hor]; ring
    rw [this, abs_div, abs_mul, abs_of_pos hP]
    have hσ : |pc.σ| = 1 := by rcases h.sign with h | h <;> simp [h]
    rw [hσ, one_mul]
    refine lt_of_le_of_lt ?_ hPε
    gcongr
    rw [abs_le]; constructor <;> linarith
  obtain ⟨l, hl1, hl2, hl⟩ := near x₁ ⟨h1, by linarith⟩
  obtain ⟨l', hl1', hl2', hl'⟩ := near x₂ ⟨by linarith, h2⟩
  -- a block between two links
  have build : ∀ m m' : ℕ, pc.c ≤ m → m < m' → m' ≤ pc.e →
      ∃ (W : Section Q) (g : ℝ → ℝ), (W.i : ℝ) = m ∧ (W.j : ℝ) + 1 = m' ∧
      Continuous g ∧ y₀ ∈ g '' heights W ∧ g '' heights W ⊆ heights U ∩ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ K ⊆ heights W, (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ K) =
        (stage U.k).φ '' (Ioo (min (pc.hor m) (pc.hor m')) (max (pc.hor m) (pc.hor m')) ×ˢ
          (g '' K))) ∧
      (∀ t ∈ heights W, (stage W.k).φ ((W.i : ℝ), t) = (stage U.k).φ (pc.hor m, g t) ∧
        (stage W.k).φ ((W.j : ℝ) + 1, t) = (stage U.k).φ (pc.hor m', g t)) ∧
      W.IsBlock (pieceSection U h) := by
    intro m m' hm hmm' hm'
    have hj : (((m' - 1 : ℕ) : ℝ)) + 1 = m' := by
      rw [Nat.cast_sub (by omega)]; simp
    refine ⟨blockSection U h m (m' - 1) hm (by omega) (by omega), pc.hgt, rfl, hj,
      by unfold Piece.hgt; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨t₀, (block_heights U h _ _ _).2 ht₀, hgt₀⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht' := (block_heights U h _ _ _).1 ht
      refine ⟨(block_point U h hm (by omega) (by omega) (x := m) ⟨le_rfl, by
        rw [hj]; exact_mod_cast hmm'.le⟩ ht).2, ?_⟩
      have := h.abs_hgt_sub_le (heights_subset_Icc _ ht') (heights_subset_Icc _ ht₀)
      rw [hgt₀] at this
      have h3 : 1 / pc.P < ε := lt_of_lt_of_le hPε hε'1
      rw [abs_le] at this
      exact ⟨by linarith, by linarith⟩
    · intro K hK
      show (stage (U.k + d)).φ '' (Ioo (m : ℝ) (((m' - 1 : ℕ) : ℝ) + 1) ×ˢ K) = _
      rw [hj, ← h.hor_image_Ioo (by exact_mod_cast hmm')]
      ext w
      constructor
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have := block_point U h hm (by omega) (by omega) (x := x) (y := t)
          ⟨hx.1.le, by rw [hj]; exact hx.2.le⟩ (hK ht)
        exact ⟨(pc.hor x, pc.hgt t), ⟨⟨x, hx, rfl⟩, ⟨t, ht, rfl⟩⟩, this.1.symm⟩
      · rintro ⟨⟨x', t'⟩, ⟨⟨x, hx, rfl⟩, ⟨t, ht, rfl⟩⟩, rfl⟩
        have := block_point U h hm (by omega) (by omega) (x := x) (y := t)
          ⟨hx.1.le, by rw [hj]; exact hx.2.le⟩ (hK ht)
        exact ⟨(x, t), ⟨hx, ht⟩, this.1⟩
    · intro t ht
      have hm'R : (m : ℝ) ≤ m' := by exact_mod_cast hmm'.le
      refine ⟨(block_point U h hm (by omega) (by omega) (x := m) ⟨le_rfl, by rw [hj]; exact hm'R⟩
        ht).1, ?_⟩
      have := (block_point U h hm (by omega) (by omega) (x := m') ⟨hm'R, by rw [hj]⟩ ht).1
      rw [← this]
      show (stage (U.k + d)).φ ((((m' - 1 : ℕ) : ℝ) + 1), t) = _
      rw [hj]
      rfl
    · exact ⟨rfl, hm, show m' - 1 ≤ pc.e - 1 by omega⟩
  have hll : l ≠ l' := by
    rintro rfl
    rw [abs_lt] at hl hl'
    linarith [hl.1, hl'.2]
  rcases lt_or_gt_of_ne hll with hlt | hlt
  · obtain ⟨W, g, -, -, hg, hy, hsub, himg, hend, hb⟩ := build l l' hl1 hlt (by omega)
    exact ⟨W, pc.hor l, pc.hor l', g, Or.inl ⟨lt_of_lt_of_le hl hε'1, lt_of_lt_of_le hl' hε'1⟩,
      hg, hy, hsub, himg, hend, pieceSection U h, pieceSection_isStrip U h, hb⟩
  · obtain ⟨W, g, -, -, hg, hy, hsub, himg, hend, hb⟩ := build l' l hl1' hlt (by omega)
    exact ⟨W, pc.hor l', pc.hor l, g, Or.inr ⟨lt_of_lt_of_le hl' hε'1, lt_of_lt_of_le hl hε'1⟩,
      hg, hy, hsub, himg, hend, pieceSection U h, pieceSection_isStrip U h, hb⟩

/-- A block of a piece section with its ends near two given positions and its heights near a
given height. -/
theorem exists_block (U : Section Q) {y₀ : ℝ} (hy₀ : y₀ ∈ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < U.j + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Section Q) (u v : ℝ) (g : ℝ → ℝ),
      ((|u - x₁| < ε ∧ |v - x₂| < ε) ∨ (|u - x₂| < ε ∧ |v - x₁| < ε)) ∧
      Continuous g ∧ y₀ ∈ g '' heights W ∧ g '' heights W ⊆ heights U ∩ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ K ⊆ heights W, (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ K) =
        (stage U.k).φ '' (Ioo (min u v) (max u v) ×ˢ (g '' K))) ∧
      (∀ t ∈ heights W, (stage W.k).φ ((W.i : ℝ), t) = (stage U.k).φ (u, g t) ∧
        (stage W.k).φ ((W.j : ℝ) + 1, t) = (stage U.k).φ (v, g t)) := by
  obtain ⟨W, u, v, g, h1, h2, h3, h4, h5, h6, -⟩ := exists_block_strip U hy₀ h1 h12 h2 hε
  exact ⟨W, u, v, g, h1, h2, h3, h4, h5, h6⟩

end Plane

end

end Erdos910.Rudin
