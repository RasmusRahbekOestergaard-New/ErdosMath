import Rudin.Continuum.Product

/-!
# Charts: later stages over a run

Fix a stage `s` and an interval `[a, b]` (with `a, b` natural numbers) inside one of its runs.
Let `comp s d` be the composite of the step maps from stage `s + d` down to stage `s`, so that
`φ_{s+d} = φ_s ∘ comp s d`. The **chart lemma** describes the part of stage `s + d` lying over
`[a, b]`: it is a finite list of *pieces* `pieces s a b d`. Each piece is a block `[c, e]` of whole
links of stage `s + d` inside a run, and `comp s d` maps `[c, e] × [0, 1]` onto `[a, b] × J` by
an affine map `(x, y) ↦ (α + σ x / P, β + σ y / P)`, with `σ = ±1` and `P ≥ 6ᵈ`.

* `IsPiece.child`: the children of a piece (one or two lanes of the next step) are pieces.
* `exists_piece`: every point of stage `s + d` over `[a, b]` lies in some piece.
* `isPiece_of_mem`: every member of the list is a piece.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

/-! ### Natural-number facts about a step -/

section Nat

variable {N u k L m L' m' : ℕ}

theorem StepNum.nat (hn : StepNum N u k L m L' m') : u = m * N + 1 ∧ k + m * N + N = L * N := by
  refine ⟨by exact_mod_cast hn.hu, ?_⟩
  have : (k : ℝ) + m * N + N = L * N := by rw [hn.hk]; ring
  exact_mod_cast this

end Nat

/-- A block `[c, e]` of links inside a run of a chain with `L` links and middle link `m`. -/
def RunI (L m c e : ℕ) : Prop := c < e ∧ ((1 ≤ c ∧ e ≤ m) ∨ (m + 1 ≤ c ∧ e + 1 ≤ L))

theorem RunI.good {L m c e : ℕ} (h : RunI L m c e) {x : ℝ} (hx : x ∈ Icc (c : ℝ) e) :
    Good L m x := by
  obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have h1' : (1 : ℝ) ≤ c := by exact_mod_cast h1
    have h2' : (e : ℝ) ≤ m := by exact_mod_cast h2
    exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have h1' : (m : ℝ) + 1 ≤ c := by exact_mod_cast h1
    have h2' : (e : ℝ) + 1 ≤ L := by exact_mod_cast h2
    exact Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem RunI.e_lt {L m c e : ℕ} (h : RunI L m c e) (hmL : m + 2 ≤ L) : e + 1 ≤ L := by
  obtain ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := h <;> omega

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

/-! ### The numbers of each step -/

theorem exists_nums (n : ℕ) : ∃ N u k, StepNum N u k (stages S₀ n).L (stages S₀ n).m
    (stages S₀ (n + 1)).L (stages S₀ (n + 1)).m ∧ stepOf S₀ n = stepMap N u k :=
  (isStep_stepOf S₀ n).stepNum (stages S₀ n).lt

/-- The number of lane squares per link in step `n`. -/
def numN (n : ℕ) : ℕ := (exists_nums S₀ n).choose

/-- The start of the outgoing lane in step `n`. -/
def numU (n : ℕ) : ℕ := (exists_nums S₀ n).choose_spec.choose

/-- The turning point in step `n`. -/
def numK (n : ℕ) : ℕ := (exists_nums S₀ n).choose_spec.choose_spec.choose

theorem nums_spec (n : ℕ) : StepNum (numN S₀ n) (numU S₀ n) (numK S₀ n) (stages S₀ n).L
    (stages S₀ n).m (stages S₀ (n + 1)).L (stages S₀ (n + 1)).m ∧
    stepOf S₀ n = stepMap (numN S₀ n) (numU S₀ n) (numK S₀ n) :=
  (exists_nums S₀ n).choose_spec.choose_spec.choose_spec

/-! ### Composites of step maps -/

/-- The composite of the step maps from stage `s + d` down to stage `s`. -/
def comp (s : ℕ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0 => id
  | d + 1 => comp s d ∘ stepOf S₀ (s + d)

theorem comp_zero (s : ℕ) : comp S₀ s 0 = id := rfl

theorem comp_succ (s d : ℕ) : comp S₀ s (d + 1) = comp S₀ s d ∘ stepOf S₀ (s + d) := rfl

theorem φ_comp (s d : ℕ) : (stages S₀ (s + d)).φ = (stages S₀ s).φ ∘ comp S₀ s d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show (stages S₀ (s + d + 1)).φ = _
    rw [φ_succ, ih, comp_succ]
    rfl

theorem stepOf_mapsTo (n : ℕ) :
    MapsTo (stepOf S₀ n) (rect (stages S₀ (n + 1)).L) (orect (stages S₀ n).L) := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ n
  exact hs.mapsTo

theorem comp_mapsTo (s d : ℕ) :
    MapsTo (comp S₀ s d) (rect (stages S₀ (s + d)).L) (rect (stages S₀ s).L) := by
  induction d with
  | zero => exact fun p hp => hp
  | succ d ih =>
    intro p hp
    exact ih (orect_subset_rect _ (stepOf_mapsTo S₀ (s + d) hp))

theorem comp_injOn (s d : ℕ) : InjOn (comp S₀ s d) (rect (stages S₀ (s + d)).L) := by
  have h := (stages S₀ (s + d)).emb.inj
  rw [φ_comp] at h
  exact h.of_comp

theorem image_rect_antitone :
    Antitone fun n => (stages S₀ n).φ '' rect (stages S₀ n).L := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [φ_succ, image_comp]
  exact image_mono ((stepOf_mapsTo S₀ n).image_subset.trans (orect_subset_rect _))

/-- The composite maps `I` in the coordinates of stage `s + d` onto `I` in those of stage `s`. -/
theorem comp_Islice (s d : ℕ) : comp S₀ s d '' Islice S₀ (s + d) = Islice S₀ s := by
  have hinj := (stages S₀ s).emb.inj
  rw [← hinj.image_eq_image_iff
    ((image_mono (Islice_subset_rect _ _)).trans (comp_mapsTo S₀ s d).image_subset)
    (Islice_subset_rect _ _), ← image_comp, ← φ_comp, image_Islice, image_Islice]
  apply Subset.antisymm
  · intro x hx
    refine mem_iInter.2 fun d' => image_rect_antitone S₀ (by omega : s + d' ≤ s + d + d') ?_
    exact mem_iInter.1 hx d'
  · intro x hx
    exact mem_iInter.2 fun d' => by
      rw [show s + d + d' = s + (d + d') by omega]; exact mem_iInter.1 hx (d + d')

/-! ### Pieces -/

/-- A piece: the block of links `[c, e]` and the affine map `(x, y) ↦ (α + σ x / P, β + σ y / P)`. -/
structure Piece where
  c : ℕ
  e : ℕ
  σ : ℝ
  P : ℝ
  α : ℝ
  β : ℝ

namespace Piece

/-- The height map of a piece. -/
def hgt (pc : Piece) (y : ℝ) : ℝ := pc.β + pc.σ * y / pc.P

/-- The horizontal map of a piece. -/
def hor (pc : Piece) (x : ℝ) : ℝ := pc.α + pc.σ * x / pc.P

/-- The heights covered by a piece. -/
def J (pc : Piece) : Set ℝ := pc.hgt '' Icc 0 1

/-- The outgoing lane of a step, over a piece in the right run. -/
def lane₁ (N u : ℕ) (pc : Piece) : Piece :=
  ⟨pc.c * N - u, pc.e * N - u, pc.σ, N * pc.P, pc.α + pc.σ * u / (N * pc.P),
    pc.β + pc.σ / (N * pc.P)⟩

/-- The returning lane of a step. -/
def lane₂ (N u k : ℕ) (pc : Piece) : Piece :=
  ⟨u + 2 * k + 1 - pc.e * N, u + 2 * k + 1 - pc.c * N, -pc.σ, N * pc.P,
    pc.α + pc.σ * ((u : ℝ) + 2 * k + 1) / (N * pc.P), pc.β + 5 * pc.σ / (N * pc.P)⟩

end Piece

open Piece

/-- `pc` is a piece of the chart of `[a, b]` (at stage `s`) at depth `d`. -/
structure IsPiece (s d a b : ℕ) (pc : Piece) : Prop where
  run : RunI (stages S₀ (s + d)).L (stages S₀ (s + d)).m pc.c pc.e
  sign : pc.σ = 1 ∨ pc.σ = -1
  scale : (6 : ℝ) ^ d ≤ pc.P
  formula : ∀ x ∈ Icc (pc.c : ℝ) pc.e, ∀ y ∈ Icc (0 : ℝ) 1,
    comp S₀ s d (x, y) = (pc.hor x, pc.hgt y)
  ends : (pc.σ = 1 ∧ pc.hor pc.c = a ∧ pc.hor pc.e = b) ∨
    (pc.σ = -1 ∧ pc.hor pc.c = b ∧ pc.hor pc.e = a)

/-- The children of a piece at stage `n`: one or two lanes. -/
def children (n : ℕ) (pc : Piece) : List Piece :=
  if (stages S₀ n).m + 1 ≤ pc.c then
    [lane₁ (numN S₀ n) (numU S₀ n) pc, lane₂ (numN S₀ n) (numU S₀ n) (numK S₀ n) pc]
  else [lane₂ (numN S₀ n) (numU S₀ n) (numK S₀ n) pc]

/-- The pieces of the chart of `[a, b]` at stage `s`, at depth `d`. -/
def pieces (s a b : ℕ) : ℕ → List Piece
  | 0 => [⟨a, b, 1, 1, 0, 0⟩]
  | d + 1 => (pieces s a b d).flatMap (children S₀ (s + d))

variable {S₀}

theorem IsPiece.P_pos {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) : 0 < pc.P :=
  lt_of_lt_of_le (by positivity) h.scale

theorem IsPiece.child {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {ch : Piece}
    (hch : ch ∈ children S₀ (s + d) pc) : IsPiece S₀ s (d + 1) a b ch := by
  obtain ⟨hn, hM⟩ := nums_spec S₀ (s + d)
  have hrun0 := h.run
  have hmL : (stages S₀ (s + d)).m + 2 ≤ (stages S₀ (s + d)).L := (stages S₀ (s + d)).lt
  have hL' : (stages S₀ (s + (d + 1))).L = numU S₀ (s + d) + 2 * numK S₀ (s + d) := hn.hL'
  have hm' : (stages S₀ (s + (d + 1))).m = numK S₀ (s + d) := hn.hm'
  unfold children at hch
  generalize numN S₀ (s + d) = N at hn hM hch
  generalize numU S₀ (s + d) = u at hn hM hch hL'
  generalize numK S₀ (s + d) = k at hn hM hch hL' hm'
  generalize (stages S₀ (s + d)).L = L at hn hrun0 hmL
  generalize (stages S₀ (s + d)).m = m at hn hrun0 hmL hch
  obtain ⟨hu, hk⟩ := hn.nat
  have hN := hn.six_le
  have hP := h.P_pos
  have hN0 : (0 : ℝ) < N := hn.N_pos
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have he1 : pc.e + 1 ≤ L := hrun0.e_lt hmL
  obtain ⟨hce, hrun⟩ := hrun0
  have hc1 : 1 ≤ pc.c := by rcases hrun with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have m1 := Nat.mul_le_mul_right N hc1
  have m2 := Nat.mul_le_mul_right N (show pc.c + 1 ≤ pc.e by omega)
  have m3 := Nat.mul_le_mul_right N he1
  simp only [Nat.succ_mul, one_mul] at m1 m2 m3
  have hscale : (6 : ℝ) ^ (d + 1) ≤ N * pc.P := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul hN6 h.scale (by positivity) hN0.le
  split_ifs at hch with hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    have hright : pc.c ≥ m + 1 := hc
    have m4 := Nat.mul_le_mul_right N hc
    simp only [Nat.succ_mul] at m4
    rcases hch with rfl | rfl
    · -- the outgoing lane
      have hcN : u ≤ pc.c * N := by omega
      have heN : u ≤ pc.e * N := by omega
      have hc' : ((pc.c * N - u : ℕ) : ℝ) = pc.c * N - u := by
        rw [Nat.cast_sub hcN]; push_cast; ring
      have he' : ((pc.e * N - u : ℕ) : ℝ) = pc.e * N - u := by
        rw [Nat.cast_sub heN]; push_cast; ring
      have hek : pc.e * N - u ≤ k := by omega
      refine ⟨?_, h.sign, hscale, ?_, ?_⟩
      · rw [hL', hm']
        exact ⟨by simp only [lane₁]; omega, Or.inl ⟨by simp only [lane₁]; omega,
          by simp only [lane₁]; omega⟩⟩
      · intro x hx y hy
        simp only [lane₁, hc', he'] at hx
        have hxk : x ≤ k := by
          have : (pc.e : ℝ) * N - u ≤ k := by rw [← he']; exact_mod_cast hek
          linarith [hx.2]
        rw [comp_succ, Function.comp_apply, hM, stepMap_of_le hxk]
        have hx' : ((u : ℝ) + x) / N ∈ Icc (pc.c : ℝ) pc.e := by
          constructor
          · rw [le_div_iff₀ hN0]; linarith [hx.1]
          · rw [div_le_iff₀ hN0]; linarith [hx.2]
        have hy' : (1 + y) / N ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by linarith [hy.1]) hN0.le
          · rw [div_le_iff₀ hN0]; linarith [hy.2]
        rw [h.formula _ hx' _ hy']
        simp only [hor, hgt, lane₁, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      · simp only [hor, lane₁, hc', he']
        rcases h.ends with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
        · left
          simp only [hor] at h1 h2
          refine ⟨hs, ?_, ?_⟩
          · rw [← h1]; field_simp; ring
          · rw [← h2]; field_simp; ring
        · right
          simp only [hor] at h1 h2
          refine ⟨hs, ?_, ?_⟩
          · rw [← h1]; field_simp; ring
          · rw [← h2]; field_simp; ring
    · -- the returning lane, over the right run
      have hcN : pc.e * N ≤ u + 2 * k + 1 := by omega
      have hcN' : pc.c * N ≤ u + 2 * k + 1 := by omega
      have hc' : ((u + 2 * k + 1 - pc.e * N : ℕ) : ℝ) = u + 2 * k + 1 - pc.e * N := by
        rw [Nat.cast_sub hcN]; push_cast; ring
      have he' : ((u + 2 * k + 1 - pc.c * N : ℕ) : ℝ) = u + 2 * k + 1 - pc.c * N := by
        rw [Nat.cast_sub hcN']; push_cast; ring
      have hk1 : k + 1 ≤ u + 2 * k + 1 - pc.e * N := by omega
      refine ⟨?_, ?_, hscale, ?_, ?_⟩
      · rw [hL', hm']
        exact ⟨by simp only [lane₂]; omega, Or.inr ⟨by simp only [lane₂]; omega,
          by simp only [lane₂]; omega⟩⟩
      · simp only [lane₂]
        rcases h.sign with hs | hs <;> [right; left] <;> simp [hs]
      · intro x hx y hy
        simp only [lane₂, hc', he'] at hx
        have hxk : (k : ℝ) + 1 ≤ x := by
          have : (k : ℝ) + 1 ≤ u + 2 * k + 1 - pc.e * N := by rw [← hc']; exact_mod_cast hk1
          linarith [hx.1]
        rw [comp_succ, Function.comp_apply, hM, stepMap_of_ge hxk]
        have hx' : ((u : ℝ) + 2 * k + 1 - x) / N ∈ Icc (pc.c : ℝ) pc.e := by
          constructor
          · rw [le_div_iff₀ hN0]; linarith [hx.2]
          · rw [div_le_iff₀ hN0]; linarith [hx.1]
        have hy' : (5 - y) / N ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by linarith [hy.2]) hN0.le
          · rw [div_le_iff₀ hN0]; linarith [hy.1]
        rw [h.formula _ hx' _ hy']
        simp only [hor, hgt, lane₂, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      · simp only [hor, lane₂, hc', he']
        rcases h.ends with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
        · right
          simp only [hor] at h1 h2
          refine ⟨by rw [hs], ?_, ?_⟩
          · rw [← h2]; field_simp; ring
          · rw [← h1]; field_simp; ring
        · left
          simp only [hor] at h1 h2
          refine ⟨by rw [hs]; ring, ?_, ?_⟩
          · rw [← h2]; field_simp; ring
          · rw [← h1]; field_simp; ring
  · -- only the returning lane
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    subst hch
    have hcN : pc.e * N ≤ u + 2 * k + 1 := by omega
    have hcN' : pc.c * N ≤ u + 2 * k + 1 := by omega
    have hc' : ((u + 2 * k + 1 - pc.e * N : ℕ) : ℝ) = u + 2 * k + 1 - pc.e * N := by
      rw [Nat.cast_sub hcN]; push_cast; ring
    have he' : ((u + 2 * k + 1 - pc.c * N : ℕ) : ℝ) = u + 2 * k + 1 - pc.c * N := by
      rw [Nat.cast_sub hcN']; push_cast; ring
    have hk1 : k + 1 ≤ u + 2 * k + 1 - pc.e * N := by omega
    refine ⟨?_, ?_, hscale, ?_, ?_⟩
    · rw [hL', hm']
      exact ⟨by simp only [lane₂]; omega, Or.inr ⟨by simp only [lane₂]; omega,
        by simp only [lane₂]; omega⟩⟩
    · simp only [lane₂]
      rcases h.sign with hs | hs <;> [right; left] <;> simp [hs]
    · intro x hx y hy
      simp only [lane₂, hc', he'] at hx
      have hxk : (k : ℝ) + 1 ≤ x := by
        have : (k : ℝ) + 1 ≤ u + 2 * k + 1 - pc.e * N := by rw [← hc']; exact_mod_cast hk1
        linarith [hx.1]
      rw [comp_succ, Function.comp_apply, hM, stepMap_of_ge hxk]
      have hx' : ((u : ℝ) + 2 * k + 1 - x) / N ∈ Icc (pc.c : ℝ) pc.e := by
        constructor
        · rw [le_div_iff₀ hN0]; linarith [hx.2]
        · rw [div_le_iff₀ hN0]; linarith [hx.1]
      have hy' : (5 - y) / N ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith [hy.2]) hN0.le
        · rw [div_le_iff₀ hN0]; linarith [hy.1]
      rw [h.formula _ hx' _ hy']
      simp only [hor, hgt, lane₂, Prod.mk.injEq]
      constructor <;> field_simp <;> ring
    · simp only [hor, lane₂, hc', he']
      rcases h.ends with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
      · right
        simp only [hor] at h1 h2
        refine ⟨by rw [hs], ?_, ?_⟩
        · rw [← h2]; field_simp; ring
        · rw [← h1]; field_simp; ring
      · left
        simp only [hor] at h1 h2
        refine ⟨by rw [hs]; ring, ?_, ?_⟩
        · rw [← h2]; field_simp; ring
        · rw [← h1]; field_simp; ring

theorem isPiece_base {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    IsPiece S₀ s 0 a b ⟨a, b, 1, 1, 0, 0⟩ where
  run := hab
  sign := Or.inl rfl
  scale := by simp
  formula x _ y _ := by simp [comp_zero, hor, hgt]
  ends := Or.inl ⟨rfl, by simp [hor], by simp [hor]⟩

theorem isPiece_of_mem {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, IsPiece S₀ s d a b pc := by
  intro d
  induction d with
  | zero =>
    intro pc hpc
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hpc
    subst hpc
    exact isPiece_base hab
  | succ d ih =>
    intro pc hpc
    obtain ⟨pc₀, hpc₀, hch⟩ := List.mem_flatMap.1 hpc
    exact (ih pc₀ hpc₀).child hch

theorem child_mem {s a b d : ℕ} {pc ch : Piece} (hpc : pc ∈ pieces S₀ s a b d)
    (hch : ch ∈ children S₀ (s + d) pc) : ch ∈ pieces S₀ s a b (d + 1) :=
  List.mem_flatMap.2 ⟨pc, hpc, hch⟩

/-- **The chart lemma, covering part.** Every point of stage `s + d` over `[a, b]` lies in one of
the pieces. -/
theorem exists_piece {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ p ∈ rect (stages S₀ (s + d)).L, (comp S₀ s d p).1 ∈ Icc (a : ℝ) b →
      ∃ pc ∈ pieces S₀ s a b d, p.1 ∈ Icc (pc.c : ℝ) pc.e := by
  intro d
  induction d with
  | zero =>
    intro p _ hp
    exact ⟨_, List.mem_singleton_self _, hp⟩
  | succ d ih =>
    intro p hp hpX
    obtain ⟨hn, hM⟩ := nums_spec S₀ (s + d)
    have hmL : (stages S₀ (s + d)).m + 2 ≤ (stages S₀ (s + d)).L := (stages S₀ (s + d)).lt
    have hqr : stepOf S₀ (s + d) p ∈ rect (stages S₀ (s + d)).L :=
      orect_subset_rect _ (stepOf_mapsTo S₀ (s + d) hp)
    obtain ⟨pc, hpc, hqc⟩ := ih _ hqr hpX
    have hpi := isPiece_of_mem hab d pc hpc
    have hgood := hpi.run.good hqc
    have hrun0 := hpi.run
    have hch₁ : (stages S₀ (s + d)).m + 1 ≤ pc.c →
        lane₁ (numN S₀ (s + d)) (numU S₀ (s + d)) pc ∈ pieces S₀ s a b (d + 1) := fun hc =>
      child_mem hpc (by unfold children; rw [if_pos hc]; simp)
    have hch₂ : lane₂ (numN S₀ (s + d)) (numU S₀ (s + d)) (numK S₀ (s + d)) pc ∈
        pieces S₀ s a b (d + 1) := child_mem hpc (by unfold children; split_ifs <;> simp)
    have hMp0 : stepMap (numN S₀ (s + d)) (numU S₀ (s + d)) (numK S₀ (s + d)) p =
        stepOf S₀ (s + d) p := by rw [hM]
    clear hM hqr
    generalize stepOf S₀ (s + d) p = q at hqc hMp0 hgood
    generalize numN S₀ (s + d) = N at hn hMp0 hch₁ hch₂
    generalize numU S₀ (s + d) = u at hn hMp0 hch₁ hch₂
    generalize numK S₀ (s + d) = k at hn hMp0 hch₂
    generalize (stages S₀ (s + d)).L = L at hn hrun0 hmL hgood
    generalize (stages S₀ (s + d)).m = m at hn hrun0 hmL hgood hch₁
    obtain ⟨hu, hk⟩ := hn.nat
    have hN := hn.six_le
    have hN0 : (0 : ℝ) < N := hn.N_pos
    have he1 : pc.e + 1 ≤ L := hrun0.e_lt hmL
    obtain ⟨hce, hrun⟩ := hrun0
    have hc1 : 1 ≤ pc.c := by rcases hrun with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    have m1 := Nat.mul_le_mul_right N hc1
    have m2 := Nat.mul_le_mul_right N (show pc.c + 1 ≤ pc.e by omega)
    have m3 := Nat.mul_le_mul_right N he1
    simp only [Nat.succ_mul, one_mul] at m1 m2 m3
    have hMp : stepMap N u k p = (q.1, q.2) := hMp0
    have hpr : p ∈ rect (stages S₀ (s + d + 1)).L := hp
    rcases hn.decode hgood hpr hMp with ⟨hxm, hpe, -⟩ | ⟨hpe, -⟩
    · -- outgoing lane: the piece is in the right run
      have hc : m + 1 ≤ pc.c := by
        by_contra hc
        rcases hrun with ⟨-, h2⟩ | ⟨h1, -⟩
        · have : (pc.e : ℝ) ≤ m := by exact_mod_cast h2
          linarith [hqc.2]
        · exact hc h1
      have m4 := Nat.mul_le_mul_right N hc
      simp only [Nat.succ_mul] at m4
      refine ⟨lane₁ N u pc, hch₁ hc, ?_⟩
      have hcN : u ≤ pc.c * N := by omega
      have heN : u ≤ pc.e * N := by omega
      simp only [lane₁]
      rw [Nat.cast_sub hcN, Nat.cast_sub heN, hpe]
      push_cast
      exact ⟨by nlinarith [hqc.1], by nlinarith [hqc.2]⟩
    · -- returning lane
      have hcN : pc.e * N ≤ u + 2 * k + 1 := by omega
      have hcN' : pc.c * N ≤ u + 2 * k + 1 := by omega
      refine ⟨lane₂ N u k pc, hch₂, ?_⟩
      simp only [lane₂]
      rw [Nat.cast_sub hcN, Nat.cast_sub hcN', hpe]
      push_cast
      exact ⟨by nlinarith [hqc.2], by nlinarith [hqc.1]⟩

/-! ### Geometry of pieces -/

namespace Piece

theorem hgt_lane₁ (N u : ℕ) (pc : Piece) (y : ℝ) :
    (lane₁ N u pc).hgt y = pc.hgt ((1 + y) / N) := by
  simp only [hgt, lane₁]; ring

theorem hgt_lane₂ (N u k : ℕ) (pc : Piece) (y : ℝ) :
    (lane₂ N u k pc).hgt y = pc.hgt ((5 - y) / N) := by
  simp only [hgt, lane₂]; ring

theorem hgt_injective {pc : Piece} (hσ : pc.σ ≠ 0) (hP : pc.P ≠ 0) : Function.Injective pc.hgt := by
  intro y y' h
  have : pc.σ * (y - y') / pc.P = 0 := by simp only [hgt] at h; linear_combination h
  rcases div_eq_zero_iff.1 this with h' | h'
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' hσ
    · linarith
  · exact absurd h' hP

/-- The inverse of the height map. -/
def hinv (pc : Piece) (t : ℝ) : ℝ := (t - pc.β) * pc.P / pc.σ

theorem hinv_hgt {pc : Piece} (hσ : pc.σ ≠ 0) (hP : pc.P ≠ 0) (y : ℝ) : pc.hinv (pc.hgt y) = y := by
  simp only [hinv, hgt]; field_simp; ring

theorem mem_J {pc : Piece} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : pc.hgt y ∈ pc.J := ⟨y, hy, rfl⟩

theorem J_lane₁_subset {N : ℕ} (hN : 2 ≤ N) (u : ℕ) (pc : Piece) : (lane₁ N u pc).J ⊆ pc.J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(1 + y) / N, ⟨div_nonneg (by linarith [hy.1]) (by linarith), ?_⟩,
    (hgt_lane₁ N u pc y).symm⟩
  rw [div_le_one (by linarith)]; linarith [hy.2]

theorem J_lane₂_subset {N : ℕ} (hN : 5 ≤ N) (u k : ℕ) (pc : Piece) : (lane₂ N u k pc).J ⊆ pc.J := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(5 - y) / N, ⟨div_nonneg (by linarith [hy.2]) (by linarith), ?_⟩,
    (hgt_lane₂ N u k pc y).symm⟩
  rw [div_le_one (by linarith)]; linarith [hy.1]

theorem disjoint_J_lanes {N : ℕ} (hN : 1 ≤ N) (u k : ℕ) {pc : Piece} (hσ : pc.σ ≠ 0)
    (hP : pc.P ≠ 0) : Disjoint (lane₁ N u pc).J (lane₂ N u k pc).J := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  rw [hgt_lane₁, hgt_lane₂] at he
  have := hgt_injective hσ hP he
  rw [div_left_inj' hN'.ne'] at this
  linarith [hy.2, hy'.2]

end Piece

theorem IsPiece.σ_ne {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) : pc.σ ≠ 0 := by
  rcases h.sign with h | h <;> rw [h] <;> norm_num

theorem IsPiece.abs_hgt_sub_le {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {y y' : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) : |pc.hgt y - pc.hgt y'| ≤ 1 / pc.P := by
  have hP := h.P_pos
  have : pc.hgt y - pc.hgt y' = pc.σ * (y - y') / pc.P := by simp only [hgt]; ring
  rw [this, abs_div, abs_mul, abs_of_pos hP]
  have hσ : |pc.σ| = 1 := by rcases h.sign with h | h <;> simp [h]
  rw [hσ, one_mul]
  gcongr
  rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]

theorem Piece.hor_eq (pc : Piece) (x : ℝ) :
    pc.hor x = pc.α + pc.σ * (x / pc.P) := by
  simp only [hor]; ring

theorem IsPiece.hor_mem_Icc {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x : ℝ}
    (hx : x ∈ Icc (pc.c : ℝ) pc.e) : pc.hor x ∈ Icc (a : ℝ) b := by
  have hP := h.P_pos
  have h1 : (pc.c : ℝ) / pc.P ≤ x / pc.P := by gcongr; exact hx.1
  have h2 : x / pc.P ≤ (pc.e : ℝ) / pc.P := by gcongr; exact hx.2
  have := h.ends
  simp only [Piece.hor_eq] at this ⊢
  rcases this with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩ <;> rw [hs] at ha hb ⊢ <;>
    constructor <;> linarith

theorem IsPiece.hor_mem_Ioo {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x : ℝ}
    (hx : x ∈ Ioo (pc.c : ℝ) pc.e) : pc.hor x ∈ Ioo (a : ℝ) b := by
  have hP := h.P_pos
  have h1 : (pc.c : ℝ) / pc.P < x / pc.P := by gcongr; exact hx.1
  have h2 : x / pc.P < (pc.e : ℝ) / pc.P := by gcongr; exact hx.2
  have := h.ends
  simp only [Piece.hor_eq] at this ⊢
  rcases this with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩ <;> rw [hs] at ha hb ⊢ <;>
    constructor <;> linarith

theorem IsPiece.hor_ends {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    (pc.hor pc.c = a ∨ pc.hor pc.c = b) ∧ (pc.hor pc.e = a ∨ pc.hor pc.e = b) := by
  rcases h.ends with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
  · exact ⟨Or.inl ha, Or.inr hb⟩
  · exact ⟨Or.inr ha, Or.inl hb⟩

theorem IsPiece.exists_hor_eq {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (a : ℝ) b) : ∃ x ∈ Ioo (pc.c : ℝ) pc.e, pc.hor x = x₀ := by
  have hP := h.P_pos
  have := h.ends
  simp only [Piece.hor_eq] at this ⊢
  rcases this with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩ <;> rw [hs] at ha hb ⊢
  · refine ⟨(x₀ - pc.α) * pc.P, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.1]
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.2]
  · refine ⟨(pc.α - x₀) * pc.P, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.2]
    · rw [← div_lt_div_iff_of_pos_right hP, mul_div_assoc, div_self hP.ne', mul_one]
      linarith [hx₀.1]

theorem IsPiece.box_subset_rect {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    Icc (pc.c : ℝ) pc.e ×ˢ Icc (0 : ℝ) 1 ⊆ rect (stages S₀ (s + d)).L := by
  have he := h.run.e_lt (stages S₀ (s + d)).lt
  have he' : (pc.e : ℝ) + 1 ≤ (stages S₀ (s + d)).L := by exact_mod_cast he
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨⟨le_trans (Nat.cast_nonneg _) hx.1, by linarith [hx.2]⟩, hy⟩

/-- Points of `I` in a piece go to points of `I`. -/
theorem IsPiece.mem_Islice {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x y : ℝ}
    (hx : x ∈ Icc (pc.c : ℝ) pc.e) (hy : y ∈ Icc (0 : ℝ) 1) (hI : (x, y) ∈ Islice S₀ (s + d)) :
    (pc.hor x, pc.hgt y) ∈ Islice S₀ s := by
  rw [← h.formula x hx y hy, ← comp_Islice S₀ s d]
  exact mem_image_of_mem _ hI

theorem lane₁_mem_children (n : ℕ) (pc : Piece) (hc : (stages S₀ n).m + 1 ≤ pc.c) :
    lane₁ (numN S₀ n) (numU S₀ n) pc ∈ children S₀ n pc := by
  unfold children; rw [if_pos hc]; simp

theorem lane₂_mem_children (n : ℕ) (pc : Piece) :
    lane₂ (numN S₀ n) (numU S₀ n) (numK S₀ n) pc ∈ children S₀ n pc := by
  unfold children; split_ifs <;> simp

theorem J_child_subset (n : ℕ) {pc ch : Piece} (hch : ch ∈ children S₀ n pc) : ch.J ⊆ pc.J := by
  have hN := (nums_spec S₀ n).1.six_le
  unfold children at hch
  split_ifs at hch
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl
    · exact J_lane₁_subset (by omega) _ _
    · exact J_lane₂_subset (by omega) _ _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    subst hch
    exact J_lane₂_subset (by omega) _ _ _

/-- The returning lane lies over the right run of the next stage. -/
theorem IsPiece.lane₂_c {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    (stages S₀ (s + d + 1)).m + 1 ≤
      (lane₂ (numN S₀ (s + d)) (numU S₀ (s + d)) (numK S₀ (s + d)) pc).c := by
  have hn := (nums_spec S₀ (s + d)).1
  have hrun0 := h.run
  have hmL : (stages S₀ (s + d)).m + 2 ≤ (stages S₀ (s + d)).L := (stages S₀ (s + d)).lt
  have hm' : (stages S₀ (s + d + 1)).m = numK S₀ (s + d) := hn.hm'
  rw [hm']
  simp only [lane₂]
  generalize numN S₀ (s + d) = N at hn
  generalize numU S₀ (s + d) = u at hn
  generalize numK S₀ (s + d) = k at hn
  generalize (stages S₀ (s + d)).L = L at hn hrun0 hmL
  generalize (stages S₀ (s + d)).m = m at hn hrun0 hmL
  obtain ⟨hu, hk⟩ := hn.nat
  have he1 : pc.e + 1 ≤ L := hrun0.e_lt hmL
  have m3 := Nat.mul_le_mul_right N he1
  simp only [Nat.succ_mul] at m3
  omega

theorem exists_two {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) {d : ℕ}
    {pc : Piece} (hpc : pc ∈ pieces S₀ s a b d) :
    ∃ g₁ ∈ pieces S₀ s a b (d + 1 + 1), ∃ g₂ ∈ pieces S₀ s a b (d + 1 + 1),
      g₁.J ⊆ pc.J ∧ g₂.J ⊆ pc.J ∧ Disjoint g₁.J g₂.J := by
  have hpi := isPiece_of_mem hab d pc hpc
  have hN := (nums_spec S₀ (s + d)).1.six_le
  by_cases hc : (stages S₀ (s + d)).m + 1 ≤ pc.c
  · have h1 := child_mem hpc (lane₁_mem_children (s + d) pc hc)
    have h2 := child_mem hpc (lane₂_mem_children (s + d) pc)
    have g1 := child_mem h1 (lane₂_mem_children (s + (d + 1)) _)
    have g2 := child_mem h2 (lane₂_mem_children (s + (d + 1)) _)
    refine ⟨_, g1, _, g2, (J_child_subset _ (lane₂_mem_children _ _)).trans
      (J_child_subset _ (lane₁_mem_children _ _ hc)),
      (J_child_subset _ (lane₂_mem_children _ _)).trans
      (J_child_subset _ (lane₂_mem_children _ _)), ?_⟩
    exact (disjoint_J_lanes (by omega) _ _ hpi.σ_ne hpi.P_pos.ne').mono
      (J_child_subset _ (lane₂_mem_children _ _)) (J_child_subset _ (lane₂_mem_children _ _))
  · have h2 := child_mem hpc (lane₂_mem_children (s + d) pc)
    have hc' := hpi.lane₂_c
    have hpi2 := isPiece_of_mem hab _ _ h2
    have hN' := (nums_spec S₀ (s + (d + 1))).1.six_le
    have g1 := child_mem h2 (lane₁_mem_children (s + (d + 1)) _ hc')
    have g2 := child_mem h2 (lane₂_mem_children (s + (d + 1)) _)
    refine ⟨_, g1, _, g2, (J_child_subset _ (lane₁_mem_children _ _ hc')).trans
      (J_child_subset _ (lane₂_mem_children _ _)),
      (J_child_subset _ (lane₂_mem_children _ _)).trans
      (J_child_subset _ (lane₂_mem_children _ _)), ?_⟩
    exact disjoint_J_lanes (by omega) _ _ hpi2.σ_ne hpi2.P_pos.ne'

/-- **Avoiding finitely many heights.** Below any piece there is a piece whose heights miss a
given finite set. -/
theorem exists_avoid {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) (F : Finset ℝ) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, ∃ D, ∃ pc' ∈ pieces S₀ s a b D,
      pc'.J ⊆ pc.J ∧ Disjoint pc'.J (F : Set ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun d pc hpc => ⟨d, pc, hpc, subset_rfl, by simp⟩
  | insert f F hf ih =>
    intro d pc hpc
    obtain ⟨D, pc', hpc', hJ, hF⟩ := ih d pc hpc
    obtain ⟨g₁, hg₁, g₂, hg₂, h1, h2, h12⟩ := exists_two hab hpc'
    rw [Finset.coe_insert]
    by_cases hf1 : f ∈ g₁.J
    · exact ⟨_, g₂, hg₂, h2.trans hJ, disjoint_insert_right.2
        ⟨fun h => Set.disjoint_left.1 h12 hf1 h, hF.mono_left h2⟩⟩
    · exact ⟨_, g₁, hg₁, h1.trans hJ, disjoint_insert_right.2 ⟨hf1, hF.mono_left h1⟩⟩

theorem base_mem_pieces (s a b : ℕ) : (⟨a, b, 1, 1, 0, 0⟩ : Piece) ∈ pieces S₀ s a b 0 :=
  List.mem_singleton_self _

end Chains

end

end Erdos910.Rudin
