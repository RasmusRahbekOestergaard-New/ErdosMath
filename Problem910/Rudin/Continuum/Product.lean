import Rudin.Continuum.Separation

/-!
# The product structure of `I` in a section (Rudin 1.4)

In the coordinates of a stage, the strip `[0, L] × [0, 1]` has two *runs*: `[1, m]` and
`[m + 1, L - 1]`, the parts away from the three bad links `0`, `m` and `L - 1`. Over a run, the next
stage consists of two horizontal lanes: the outgoing lane at heights `[1/N, 2/N]` and the returning
lane at heights `[4/N, 5/N]`. Each lane is an affine copy of a run of the next stage. The fold lies
over the last link, outside both runs.

So above a run, every later stage, and hence `I`, looks the same over every vertical line:
`I ∩ (run × ℝ) = run × H` for one set of heights `H`. The heights shrink by a factor `N ≥ 6` in each
step, so `H` contains no interval.

The main result is `Plane.section_prod`: for a section `U` of `Γₖ` spanning links `i … j`,
`I ∩ (Lᵢ ∪ … ∪ Lⱼ) = φ ([i, j + 1] × H)` and `U = φ ((i, j + 1) × H)`, with `H ⊆ (0, 1)` compact,
nonempty and totally disconnected.
-/

open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

/-! ### Runs -/

/-- `x` lies in one of the two runs `[1, m]`, `[m + 1, L - 1]`. -/
def Good (L m : ℕ) (x : ℝ) : Prop :=
  x ∈ Icc (1 : ℝ) m ∨ x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1)

/-- `x` and `x'` lie in the same run. -/
def InRun (L m : ℕ) (x x' : ℝ) : Prop :=
  (x ∈ Icc (1 : ℝ) m ∧ x' ∈ Icc (1 : ℝ) m) ∨
    (x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1) ∧ x' ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1))

theorem InRun.good_left {L m : ℕ} {x x' : ℝ} (h : InRun L m x x') : Good L m x :=
  h.imp And.left And.left

theorem InRun.good_right {L m : ℕ} {x x' : ℝ} (h : InRun L m x x') : Good L m x' :=
  h.imp And.right And.right

theorem Good.bounds {L m : ℕ} {x : ℝ} (hmL : m + 2 ≤ L) (h : Good L m x) :
    1 ≤ x ∧ x ≤ (L : ℝ) - 1 := by
  have : (m : ℝ) + 2 ≤ L := by exact_mod_cast hmL
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### The numbers of a step -/

/-- The numbers of a step: `N ≥ 6` lane squares per link, the outgoing lane starts at
`u = m N + 1` and turns at `k = (L - 1 - m) N`; the new chain has length `u + 2 k` and middle
link `k`. -/
structure StepNum (N u k L m L' m' : ℕ) : Prop where
  six_le : 6 ≤ N
  hu : (u : ℝ) = m * N + 1
  hk : (k : ℝ) = ((L : ℝ) - 1 - m) * N
  hmL : m + 2 ≤ L
  hL' : L' = u + 2 * k
  hm' : m' = k

theorem IsStep.stepNum {L m L' m' : ℕ} {M : ℝ × ℝ → ℝ × ℝ} (h : IsStep L m L' m' M)
    (hmL : m + 2 ≤ L) : ∃ N u k, StepNum N u k L m L' m' ∧ M = stepMap N u k := by
  obtain ⟨N, hN, hM, hL', hm'⟩ := h
  have hc : ((L - 1 - m : ℕ) : ℝ) = (L : ℝ) - 1 - m := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  exact ⟨N, m * N + 1, (L - 1 - m) * N,
    ⟨hN, by push_cast; ring, by rw [Nat.cast_mul, hc], hmL, hL', hm'⟩, hM⟩

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem StepNum.N_pos : (0 : ℝ) < N := by
  have : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
  linarith

/-- A point of the new strip that lands over a run lies in one of the two lanes, and is
determined by the image. -/
theorem StepNum.decode {x y : ℝ} (hx : Good L m x) {p : ℝ × ℝ} (hp : p ∈ rect L')
    (hMp : stepMap N u k p = (x, y)) :
    ((m : ℝ) + 1 ≤ x ∧ p = (x * N - u, N * y - 1) ∧ y ≤ 2 / N) ∨
    (p = (u + 2 * k + 1 - x * N, 5 - N * y) ∧ 4 / N ≤ y) := by
  have hN0 := hn.N_pos
  have hNn : 0 < N := by have := hn.six_le; omega
  have hu := hn.hu
  have hk := hn.hk
  have hxL := (hx.bounds hn.hmL).2
  obtain ⟨p1, p2⟩ := p
  obtain ⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩⟩ := hp
  simp only at hp1 hp1' hp2 hp2'
  rcases le_or_gt p1 k with h | h
  · rw [stepMap_of_le h, Prod.mk.injEq] at hMp
    obtain ⟨h1, h2⟩ := hMp
    have e1 : x * N = u + p1 := by rw [← h1]; field_simp
    have e2 : y * N = 1 + p2 := by rw [← h2]; field_simp
    have hxm : (m : ℝ) + 1 ≤ x := by
      rcases hx with ⟨-, h⟩ | ⟨h, -⟩
      · have := mul_le_mul_of_nonneg_right h hN0.le
        exfalso; linarith
      · exact h
    left
    refine ⟨hxm, Prod.ext (by simp only; linarith) (by simp only; linarith), ?_⟩
    rw [le_div_iff₀ hN0]; linarith
  rcases le_or_gt ((k : ℝ) + 1) p1 with h' | h'
  · rw [stepMap_of_ge h', Prod.mk.injEq] at hMp
    obtain ⟨h1, h2⟩ := hMp
    have e1 : x * N = u + 2 * k + 1 - p1 := by rw [← h1]; field_simp
    have e2 : y * N = 5 - p2 := by rw [← h2]; field_simp
    right
    refine ⟨Prod.ext (by simp only; linarith) (by simp only; linarith), ?_⟩
    rw [div_le_iff₀ hN0]; linarith
  · exfalso
    have hmem : ((p1, p2) : ℝ × ℝ) ∈ slink k := ⟨⟨h.le, h'.le⟩, hp2, hp2'⟩
    have := image_fold (u₀ := u) hNn (mem_image_of_mem _ hmem)
    rw [hMp] at this
    obtain ⟨⟨hx', -⟩, -⟩ := this
    rw [div_le_iff₀ hN0] at hx'
    have := mul_le_mul_of_nonneg_right hxL hN0.le
    linarith

theorem StepNum.encode₁ {x q : ℝ} (hx : x * N - u ≤ k) :
    stepMap N u k (x * N - u, q) = (x, (1 + q) / N) := by
  have hN0 := hn.N_pos
  rw [stepMap_of_le hx, Prod.mk.injEq]
  exact ⟨by rw [div_eq_iff hN0.ne']; ring, rfl⟩

theorem StepNum.encode₂ {x q : ℝ} (hx : (k : ℝ) + 1 ≤ u + 2 * k + 1 - x * N) :
    stepMap N u k (u + 2 * k + 1 - x * N, q) = (x, (5 - q) / N) := by
  have hN0 := hn.N_pos
  rw [stepMap_of_ge hx, Prod.mk.injEq]
  exact ⟨by rw [div_eq_iff hN0.ne']; ring, rfl⟩

/-- The outgoing lane over the right run comes from the left run of the new strip. -/
theorem StepNum.run₁ {x : ℝ} (hx : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1)) :
    x * N - u ∈ Icc (1 : ℝ) m' := by
  have hN0 := hn.N_pos
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
  have hu := hn.hu
  have hk := hn.hk
  rw [hn.hm']
  have a := mul_le_mul_of_nonneg_right hx.1 hN0.le
  have b := mul_le_mul_of_nonneg_right hx.2 hN0.le
  constructor <;> linarith

/-- The returning lane over either run comes from the right run of the new strip. -/
theorem StepNum.run₂ {x : ℝ} (hx : Good L m x) :
    u + 2 * k + 1 - x * N ∈ Icc ((m' : ℝ) + 1) ((L' : ℝ) - 1) := by
  have hN0 := hn.N_pos
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
  have hu := hn.hu
  have hk := hn.hk
  obtain ⟨h1, h2⟩ := hx.bounds hn.hmL
  rw [hn.hm', hn.hL']
  push_cast
  have a := mul_le_mul_of_nonneg_right h1 hN0.le
  have b := mul_le_mul_of_nonneg_right h2 hN0.le
  constructor <;> linarith

/-- If a set over the new strip looks the same over every vertical line within a run, so does
its image. -/
theorem StepNum.indep {A : Set (ℝ × ℝ)} (hA : A ⊆ rect L')
    (hind : ∀ x x' y, InRun L' m' x x' → (x, y) ∈ A → (x', y) ∈ A) {x x' y : ℝ}
    (hxx : InRun L m x x') (h : (x, y) ∈ stepMap N u k '' A) : (x', y) ∈ stepMap N u k '' A := by
  have hN0 := hn.N_pos
  obtain ⟨p, hpA, hMp⟩ := h
  rcases hn.decode hxx.good_left (hA hpA) hMp with ⟨hxm, rfl, -⟩ | ⟨rfl, -⟩
  · have hr : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1) ∧ x' ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1) := by
      rcases hxx with ⟨⟨-, h⟩, -⟩ | h
      · exfalso; linarith
      · exact h
    refine ⟨(x' * N - u, N * y - 1), hind _ _ _ (Or.inl ⟨hn.run₁ hr.1, hn.run₁ hr.2⟩) hpA, ?_⟩
    have := (hn.run₁ hr.2).2
    rw [hn.hm'] at this
    rw [hn.encode₁ this]
    congr 1
    field_simp
    ring
  · refine ⟨(u + 2 * k + 1 - x' * N, 5 - N * y),
      hind _ _ _ (Or.inr ⟨hn.run₂ hxx.good_left, hn.run₂ hxx.good_right⟩) hpA, ?_⟩
    have := (hn.run₂ hxx.good_right).1
    rw [hn.hm'] at this
    rw [hn.encode₂ this]
    congr 1
    field_simp
    ring

/-- Vertical intervals over a run shrink by the factor `N`. -/
theorem StepNum.noInterval {A : Set (ℝ × ℝ)} (hA : A ⊆ rect L') {δ : ℝ} (hδ : 0 ≤ δ)
    (hind : ∀ x y₁ y₂, Good L' m' x → (∀ y ∈ Icc y₁ y₂, (x, y) ∈ A) → y₂ - y₁ ≤ δ)
    {x y₁ y₂ : ℝ} (hx : Good L m x) (h : ∀ y ∈ Icc y₁ y₂, (x, y) ∈ stepMap N u k '' A) :
    y₂ - y₁ ≤ δ / N := by
  have hN0 := hn.N_pos
  rcases lt_or_ge y₂ y₁ with hy | hy
  · have : 0 ≤ δ / N := div_nonneg hδ hN0.le
    linarith
  have dec : ∀ y ∈ Icc y₁ y₂, ∃ p ∈ A, ((m : ℝ) + 1 ≤ x ∧ p = (x * N - u, N * y - 1) ∧ y ≤ 2 / N) ∨
      (p = (u + 2 * k + 1 - x * N, 5 - N * y) ∧ 4 / N ≤ y) := by
    intro y hy
    obtain ⟨p, hpA, hMp⟩ := h y hy
    exact ⟨p, hpA, hn.decode hx (hA hpA) hMp⟩
  have h24 : 2 / (N : ℝ) < 4 / N := div_lt_div_of_pos_right (by norm_num) hN0
  rw [le_div_iff₀ hN0]
  obtain ⟨p₁, -, h₁⟩ := dec y₁ ⟨le_rfl, hy⟩
  obtain ⟨p₂, -, h₂⟩ := dec y₂ ⟨hy, le_rfl⟩
  rcases h₁ with ⟨hxm, -, hy₁⟩ | ⟨-, hy₁⟩
  · rcases h₂ with ⟨-, -, hy₂⟩ | ⟨-, hy₂⟩
    · -- everything in the outgoing lane
      have hr : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1) := ⟨hxm, (hx.bounds hn.hmL).2⟩
      have := hind (x * N - u) (N * y₁ - 1) (N * y₂ - 1) (Or.inl (hn.run₁ hr)) ?_
      · linarith
      intro w hw
      have hwy : (w + 1) / N ∈ Icc y₁ y₂ := by
        constructor
        · rw [le_div_iff₀ hN0]; linarith [hw.1]
        · rw [div_le_iff₀ hN0]; linarith [hw.2]
      obtain ⟨p, hpA, H⟩ := dec _ hwy
      rcases H with ⟨-, rfl, -⟩ | ⟨-, H⟩
      · convert hpA using 2
        field_simp
        ring
      · exfalso; linarith [hwy.2]
    · -- a height between the lanes would have no preimage
      exfalso
      have h3 : 3 / (N : ℝ) ∈ Icc y₁ y₂ := by
        constructor
        · exact hy₁.trans (div_le_div_of_nonneg_right (by norm_num) hN0.le)
        · exact (div_le_div_of_nonneg_right (by norm_num) hN0.le).trans hy₂
      obtain ⟨p, -, H⟩ := dec _ h3
      rcases H with ⟨-, -, H⟩ | ⟨-, H⟩
      · have := div_lt_div_of_pos_right (show (2 : ℝ) < 3 by norm_num) hN0
        linarith
      · have := div_lt_div_of_pos_right (show (3 : ℝ) < 4 by norm_num) hN0
        linarith
  · -- everything in the returning lane
    have := hind (u + 2 * k + 1 - x * N) (5 - N * y₂) (5 - N * y₁) (Or.inr (hn.run₂ hx)) ?_
    · linarith
    intro w hw
    have hwy : (5 - w) / N ∈ Icc y₁ y₂ := by
      constructor
      · rw [le_div_iff₀ hN0]; linarith [hw.2]
      · rw [div_le_iff₀ hN0]; linarith [hw.1]
    obtain ⟨p, hpA, H⟩ := dec _ hwy
    rcases H with ⟨-, -, H⟩ | ⟨rfl, -⟩
    · exfalso; linarith [hwy.1]
    · convert hpA using 2
      field_simp
      ring

end Step

/-! ### The approximations of `I` in the coordinates of a stage -/

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

/-- The step map from stage `n + 1` to stage `n`. -/
def stepOf (n : ℕ) : ℝ × ℝ → ℝ × ℝ := Classical.choose (stages_next S₀ n)

theorem φ_succ (n : ℕ) : (stages S₀ (n + 1)).φ = (stages S₀ n).φ ∘ stepOf S₀ n :=
  (Classical.choose_spec (stages_next S₀ n)).choose_spec.1

theorem stepData_stepOf (n : ℕ) : ∃ η, StepData (stages S₀ n).L (stages S₀ n).m
    (stages S₀ (n + 1)).L (stages S₀ (n + 1)).m (stepOf S₀ n) η :=
  ⟨_, (Classical.choose_spec (stages_next S₀ n)).choose_spec.2.1⟩

theorem isStep_stepOf (n : ℕ) : IsStep (stages S₀ n).L (stages S₀ n).m
    (stages S₀ (n + 1)).L (stages S₀ (n + 1)).m (stepOf S₀ n) :=
  (Classical.choose_spec (stages_next S₀ n)).choose_spec.2.2.1

/-- Stage `s + d`, in the coordinates of stage `s`. -/
def approx : ℕ → ℕ → Set (ℝ × ℝ)
  | s, 0 => rect (stages S₀ s).L
  | s, d + 1 => stepOf S₀ s '' approx (s + 1) d

theorem approx_zero (s : ℕ) : approx S₀ s 0 = rect (stages S₀ s).L := rfl

theorem approx_succ (s d : ℕ) : approx S₀ s (d + 1) = stepOf S₀ s '' approx S₀ (s + 1) d := rfl

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem isCompact_approx (s d : ℕ) : IsCompact (approx S₀ s d) := by
  induction d generalizing s with
  | zero => exact isCompact_rect _
  | succ d ih =>
    obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
    exact (ih (s + 1)).image hs.cont

theorem image_approx (s d : ℕ) :
    (stages S₀ s).φ '' approx S₀ s d = (stages S₀ (s + d)).φ '' rect (stages S₀ (s + d)).L := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [approx_succ, ← image_comp, ← φ_succ, ih, show s + 1 + d = s + (d + 1) by omega]

/-- Over a run, every approximation looks the same over every vertical line. -/
theorem approx_indep (d : ℕ) : ∀ s x x' y, InRun (stages S₀ s).L (stages S₀ s).m x x' →
    (x, y) ∈ approx S₀ s d → (x', y) ∈ approx S₀ s d := by
  induction d with
  | zero =>
    intro s x x' y hxx h
    obtain ⟨-, h2⟩ := (hxx.good_right).bounds (stages S₀ s).lt
    obtain ⟨h1, -⟩ := (hxx.good_right).bounds (stages S₀ s).lt
    exact ⟨⟨by linarith, by linarith⟩, h.2⟩
  | succ d ih =>
    intro s x x' y hxx h
    obtain ⟨N, u, k, hn, hM⟩ := (isStep_stepOf S₀ s).stepNum (stages S₀ s).lt
    rw [approx_succ, hM] at h ⊢
    exact hn.indep (approx_subset_rect S₀ _ _) (ih (s + 1)) hxx h

/-- Over a run, vertical intervals in the `d`-th approximation have length at most `6⁻ᵈ`. -/
theorem approx_noInterval (d : ℕ) : ∀ s x y₁ y₂, Good (stages S₀ s).L (stages S₀ s).m x →
    (∀ y ∈ Icc y₁ y₂, (x, y) ∈ approx S₀ s d) → y₂ - y₁ ≤ (1 / 6 : ℝ) ^ d := by
  induction d with
  | zero =>
    intro s x y₁ y₂ _ h
    rcases lt_or_ge y₂ y₁ with hy | hy
    · simp only [pow_zero]; linarith
    · have h1 := (h y₁ ⟨le_rfl, hy⟩).2
      have h2 := (h y₂ ⟨hy, le_rfl⟩).2
      simp only [pow_zero]
      linarith [h1.1, h2.2]
  | succ d ih =>
    intro s x y₁ y₂ hx h
    obtain ⟨N, u, k, hn, hM⟩ := (isStep_stepOf S₀ s).stepNum (stages S₀ s).lt
    rw [approx_succ, hM] at h
    have hδ : (0 : ℝ) ≤ (1 / 6) ^ d := by positivity
    refine (hn.noInterval (approx_subset_rect S₀ _ _) hδ (ih (s + 1)) hx h).trans ?_
    have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hn.six_le
    rw [pow_succ, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left hδ (by norm_num) hN6

/-- `I`, in the coordinates of stage `s`. -/
def Islice (s : ℕ) : Set (ℝ × ℝ) := ⋂ d, approx S₀ s d

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem isClosed_Islice (s : ℕ) : IsClosed (Islice S₀ s) :=
  isClosed_iInter fun d => (isCompact_approx S₀ s d).isClosed

theorem image_Islice (s : ℕ) :
    (stages S₀ s).φ '' Islice S₀ s = ⋂ d, (stages S₀ (s + d)).φ '' rect (stages S₀ (s + d)).L := by
  rw [Islice, InjOn.image_iInter_eq ((stages S₀ s).emb.inj.mono
    (iUnion_subset fun d => approx_subset_rect S₀ s d))]
  exact iInter_congr fun d => image_approx S₀ s d

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

theorem Islice_noInterval {s : ℕ} {x y₁ y₂ : ℝ} (hx : Good (stages S₀ s).L (stages S₀ s).m x)
    (h : ∀ y ∈ Icc y₁ y₂, (x, y) ∈ Islice S₀ s) : y₂ ≤ y₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hlt) (show (1 / 6 : ℝ) < 1 by norm_num)
  have := approx_noInterval S₀ d s x y₁ y₂ hx fun y hy => mem_iInter.1 (h y hy) d
  linarith

end Chains

/-! ### Edges of a block of links -/

namespace Chains

variable {E : Type} [MetricSpace E]

/-- A point of the strip that can be approached from outside `A` is not in the interior of
`φ '' A`. -/
theorem Emb.not_mem_interior_image {L : ℕ} {φ : ℝ × ℝ → E} (h : Emb L φ) {A : Set (ℝ × ℝ)}
    (hA : A ⊆ rect L) {p : ℝ × ℝ} (hp : p ∈ rect L)
    (hq : ∀ ε > 0, ∃ q ∈ rect L, q ∉ A ∧ dist q p < ε) : φ p ∉ interior (φ '' A) := by
  intro hint
  obtain ⟨u, hu, hpre⟩ := _root_.continuousOn_iff'.1 h.cont _ isOpen_interior
  have hpu : p ∈ u := by
    have : p ∈ φ ⁻¹' interior (φ '' A) ∩ rect L := ⟨hint, hp⟩
    rw [hpre] at this
    exact this.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu p hpu
  obtain ⟨q, hqr, hqA, hqd⟩ := hq ε hε
  have : q ∈ φ ⁻¹' interior (φ '' A) ∩ rect L := by
    rw [hpre]; exact ⟨hball (mem_ball.2 hqd), hqr⟩
  obtain ⟨a, ha, hae⟩ := interior_subset this.1
  exact hqA (h.inj (hA ha) hqr hae ▸ ha)

/-- Links `i … j` of the standard strip form `[i, j + 1] × [0, 1]`. -/
theorem iUnion_slink {i j : ℕ} (hij : i ≤ j) :
    ⋃ l ∈ Icc i j, slink l = Icc (i : ℝ) (j + 1) ×ˢ Icc 0 1 := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun l hl => ?_
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
    have hi : (i : ℝ) ≤ l := by exact_mod_cast hl.1
    have hj : (l : ℝ) ≤ j := by exact_mod_cast hl.2
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  · rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, hy⟩
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) h1
    rcases le_or_gt ⌊x⌋₊ j with hf | hf
    · refine mem_iUnion₂.2 ⟨⌊x⌋₊, ⟨Nat.le_floor h1, hf⟩, ⟨Nat.floor_le hx0, ?_⟩, hy⟩
      exact (Nat.lt_floor_add_one x).le
    · refine mem_iUnion₂.2 ⟨j, ⟨hij, le_rfl⟩, ⟨?_, h2⟩, hy⟩
      have : ((j + 1 : ℕ) : ℝ) ≤ x := (Nat.cast_le.2 hf).trans (Nat.floor_le hx0)
      push_cast at this
      linarith

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

/-- `I` meets every link. -/
theorem I_inter_link_nonempty (n : ℕ) {i : ℕ} (hi : i < (Q.Γ n).len) :
    (Q.I ∩ (Q.Γ n).link i).Nonempty := by
  have hpc := Q.isConnected_I.isPreconnected
  obtain ⟨ha, hb, hc⟩ := Q.abc_mem_I
  obtain ⟨N, r, hr, rfl⟩ : ∃ N r, r < 3 ∧ n = 3 * N + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  interval_cases r
  · exact (Q.type_mod N).1.inter_link_nonempty hpc (Q.I_subset_star _) ha hc hi
  · exact (Q.type_mod N).2.1.inter_link_nonempty hpc (Q.I_subset_star _) hb ha hi
  · exact (Q.type_mod N).2.2.inter_link_nonempty hpc (Q.I_subset_star _) hc hb hi

end RudinSeq

/-! ### Sections of the concrete continuum -/

namespace Plane

open Chains
open RudinSeq (Section)

theorem star_eq (n : ℕ) : (Q.Γ n).star = (stage n).φ '' rect (stage n).L :=
  star_toChain (stage n).emb (by have := (stage n).lt; omega)

/-- `I`, seen in the coordinates of the stage of `Γₖ`. -/
theorem I_eq (k : ℕ) : Q.I = (stage k).φ '' Islice (base planeHomeomorph) (k + 1) := by
  rw [image_Islice]
  have h : ∀ d, (stages (base planeHomeomorph) (k + 1 + d)).φ ''
      rect (stages (base planeHomeomorph) (k + 1 + d)).L = (Q.Γ (k + d)).star := by
    intro d
    rw [star_eq, show k + 1 + d = k + d + 1 by omega]
  simp only [h]
  apply Subset.antisymm
  · exact subset_iInter fun d => iInter_subset _ (k + d)
  · intro x hx
    exact mem_iInter.2 fun n => Q.star_antitone (Nat.le_add_left n k) (mem_iInter.1 hx n)

/-- The middle link of `Γₖ` contains one of `a`, `b`, `c`. -/
theorem mid_bad (k : ℕ) :
    Q.a ∈ (Q.Γ k).link (stage k).m ∨ Q.b ∈ (Q.Γ k).link (stage k).m ∨
      Q.c ∈ (Q.Γ k).link (stage k).m := by
  have hmem : pt (base planeHomeomorph) (1 + (k : Fin 3)) ∈ (Q.Γ k).link (stage k).m := by
    have := interior_subset (pt_mem (base planeHomeomorph) (1 + (k : Fin 3)) k)
    rwa [add_sub_cancel_right] at this
  rcases pt_cases (base planeHomeomorph) (1 + (k : Fin 3)) with h | h | h
  · rw [h] at hmem; exact Or.inl hmem
  · rw [h] at hmem; exact Or.inr (Or.inl hmem)
  · rw [h] at hmem; exact Or.inr (Or.inr hmem)

/-- The links of a section lie over a single run. -/
theorem Section.inRun (U : Section Q) {x x' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1))
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) :
    InRun (stages (base planeHomeomorph) (U.k + 1)).L (stages (base planeHomeomorph) (U.k + 1)).m
      x x' := by
  have hL : U.j + 1 < (stage U.k).L := U.j_lt
  have hi : (1 : ℝ) ≤ U.i := by exact_mod_cast U.one_le_i
  have hm : U.j < (stage U.k).m ∨ (stage U.k).m < U.i := by
    by_contra hc
    push Not at hc
    have := U.nobad _ hc.2 hc.1
    rcases mid_bad U.k with h | h | h
    · exact this.1 h
    · exact this.2.1 h
    · exact this.2.2 h
  rcases hm with hm | hm
  · have : (U.j : ℝ) + 1 ≤ (stage U.k).m := by exact_mod_cast hm
    exact Or.inl ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx'.1], by linarith [hx'.2]⟩⟩
  · have h1 : ((stage U.k).m : ℝ) + 1 ≤ U.i := by exact_mod_cast hm
    have h2 : (U.j : ℝ) + 2 ≤ (stage U.k).L := by exact_mod_cast hL
    exact Or.inr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx'.1], by linarith [hx'.2]⟩⟩

theorem Section.links_eq (U : Section Q) :
    U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ Icc 0 1) := by
  rw [← iUnion_slink U.i_le_j, image_iUnion₂]
  rfl

/-- The heights of a section: `I` over its links is `[i, j + 1] × heights U`, in the coordinates
of the stage of `Γₖ`. -/
def heights (U : Section Q) : Set ℝ :=
  {y | ((U.i : ℝ), y) ∈ Islice (base planeHomeomorph) (U.k + 1)}

section heights

variable (U : Section Q)

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem mem_Islice_iff {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) :
    (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1) ↔ y ∈ heights U := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  exact ⟨fun h => Islice_indep _ (Section.inRun U hx hiX) h,
    fun h => Islice_indep _ (Section.inRun U hiX hx) h⟩

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem isCompact_heights : IsCompact (heights U) :=
  isCompact_Icc.of_isClosed_subset ((isClosed_Islice _ _).preimage (by fun_prop))
    (heights_subset_Icc U)

theorem isTotallyDisconnected_heights : IsTotallyDisconnected (heights U) := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  intro t hts htc y₁ hy₁ y₂ hy₂
  have hgood := (Section.inRun U hiX hiX).good_left
  have hno : ∀ a ∈ t, ∀ b ∈ t, a ≤ b → b ≤ a := fun a ha b hb hab =>
    Islice_noInterval _ hgood fun y hy => hts (htc.Icc_subset ha hb hy)
  rcases le_total y₁ y₂ with h | h
  · exact le_antisymm h (hno _ hy₁ _ hy₂ h)
  · exact le_antisymm (hno _ hy₂ _ hy₁ h) h

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

theorem I_inter_links :
    Q.I ∩ U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  rw [I_eq U.k, Section.links_eq, ← (stage U.k).emb.inj.image_inter (Islice_subset_rect _ _)
    (box_subset_rect U subset_rfl subset_rfl)]
  congr 1
  ext ⟨x, y⟩
  exact ⟨fun h => ⟨h.2.1, (mem_Islice_iff U h.2.1).1 h.1⟩,
    fun h => ⟨(mem_Islice_iff U h.1).2 h.2, h.1, heights_subset_Icc U h.2⟩⟩

theorem heights_nonempty : (heights U).Nonempty := by
  obtain ⟨q, hqI, hql⟩ := Q.I_inter_link_nonempty U.k (i := U.i) (by
    show U.i < (stage U.k).L; have := U.i_le_j; have : U.j + 1 < (stage U.k).L := U.j_lt; omega)
  have hql' : q ∈ U.links := mem_iUnion₂.2 ⟨U.i, ⟨le_rfl, U.i_le_j⟩, hql⟩
  obtain ⟨⟨x, y⟩, hp, -⟩ := (I_inter_links U ▸ ⟨hqI, hql'⟩ :
    q ∈ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U))
  exact ⟨y, hp.2⟩

theorem carrier_eq : U.carrier = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  set S := stage U.k
  set X := Icc (U.i : ℝ) (U.j + 1)
  have hXr := box_subset_rect U (subset_refl X) subset_rfl
  have hinter := I_inter_links U
  have hHo := heights_subset_Ioo U
  have hHc := heights_subset_Icc U
  apply Subset.antisymm
  · rintro q ⟨hqI, hqint⟩
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ :=
      (hinter ▸ ⟨hqI, interior_subset hqint⟩ : q ∈ S.φ '' (X ×ˢ heights U))
    have hy01 := hHc hy
    rw [Section.links_eq] at hqint
    have hxr : ((x, y) : ℝ × ℝ) ∈ rect S.L := hXr ⟨hx, hy01⟩
    have edge : ∀ x₀ : ℝ, (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
        ((x₀ + δ, y) ∈ rect S.L ∧ (x₀ + δ, y) ∉ X ×ˢ Icc (0 : ℝ) 1) ∨
        ((x₀ - δ, y) ∈ rect S.L ∧ (x₀ - δ, y) ∉ X ×ˢ Icc (0 : ℝ) 1)) → x ≠ x₀ := by
      intro x₀ hδ hx₀
      subst hx₀
      refine S.emb.not_mem_interior_image hXr hxr (fun ε hε => ?_) hqint
      obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ < ε :=
        ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num), min_le_right _ _,
          (min_le_left _ _).trans_lt (half_lt_self hε)⟩
      rcases hδ δ hδ0 hδ1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨_, h1, h2, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, show x + δ - x = δ by ring,
          abs_of_pos hδ0, max_eq_left hδ0.le]
        exact hδε
      · refine ⟨_, h1, h2, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, show x - δ - x = -δ by ring, abs_neg,
          abs_of_pos hδ0, max_eq_left hδ0.le]
        exact hδε
    have hxi : x ≠ U.i := edge _ fun δ hδ0 hδ1 => Or.inr
      ⟨⟨⟨by linarith, by linarith⟩, hy01⟩, fun h => by linarith [h.1.1]⟩
    have hxj : x ≠ U.j + 1 := edge _ fun δ hδ0 hδ1 => Or.inl
      ⟨⟨⟨by linarith, by linarith⟩, hy01⟩, fun h => by linarith [h.1.2]⟩
    exact ⟨_, ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hxi), lt_of_le_of_ne hx.2 hxj⟩, hy⟩, rfl⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine ⟨(hinter ▸ ⟨_, ⟨Ioo_subset_Icc_self hx, hy⟩, rfl⟩ :
      S.φ (x, y) ∈ Q.I ∩ U.links).1, ?_⟩
    rw [Section.links_eq]
    refine interior_mono (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) ?_
    refine S.emb.image_subset_interior (s := Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights U)
      (prod_mono subset_rfl hHo) (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
      (isOpen_Ioo.prod isOpen_Ioo) ⟨_, ⟨hx, hy⟩, rfl⟩

theorem closure_carrier :
    closure U.carrier = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hsub := box_subset_rect U subset_rfl (heights_subset_Icc U)
  have hcpt : IsCompact (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) :=
    isCompact_Icc.prod (isCompact_heights U)
  have hcl : closure (Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights U) =
      Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U := by
    rw [closure_prod_eq, closure_Ioo (by linarith), (isCompact_heights U).isClosed.closure_eq]
  rw [carrier_eq]
  apply Subset.antisymm
  · exact closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      (hcpt.image_of_continuousOn ((stage U.k).emb.cont.mono hsub)).isClosed
  · rw [← hcl]
    exact ContinuousOn.image_closure ((stage U.k).emb.cont.mono (hcl ▸ hsub))

/-- The points of `closure U \ U`: the two vertical edges. -/
theorem frontier_carrier {p : E} : p ∈ closure U.carrier \ U.carrier ↔
    ∃ x y : ℝ, (x = U.i ∨ x = U.j + 1) ∧ y ∈ heights U ∧ p = (stage U.k).φ (x, y) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hinj := (stage U.k).emb.inj
  have hsub := box_subset_rect U subset_rfl (heights_subset_Icc U)
  rw [closure_carrier, carrier_eq]
  constructor
  · rintro ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hn⟩
    refine ⟨x, y, ?_, hy, rfl⟩
    by_contra hc
    push Not at hc
    exact hn ⟨(x, y), ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hc.1), lt_of_le_of_ne hx.2 hc.2⟩, hy⟩, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    have hxI : x ∈ Icc (U.i : ℝ) (U.j + 1) := by
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
    refine ⟨⟨(x, y), ⟨hxI, hy⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩
    have := hinj (hsub ⟨Ioo_subset_Icc_self hx', hy'⟩) (hsub ⟨hxI, hy⟩) he
    simp only [Prod.mk.injEq] at this
    rcases hx with rfl | rfl
    · exact (lt_irrefl _ (this.1 ▸ hx'.1))
    · exact (lt_irrefl _ (this.1 ▸ hx'.2))

/-- The end of `U` towards `L_{i-1}` is the left edge `φ ({i} × H)`. -/
theorem end₀_eq : U.end₀ = (stage U.k).φ '' ({(U.i : ℝ)} ×ˢ heights U) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hinj := (stage U.k).emb.inj
  have hsub := box_subset_rect U subset_rfl (heights_subset_Icc U)
  have hc : ((U.i - 1 : ℕ) : ℝ) = U.i - 1 := by rw [Nat.cast_sub U.one_le_i]; simp
  have hlr : slink (U.i - 1) ⊆ rect (stage U.k).L :=
    slink_subset_rect (by have := U.i_le_j; have : U.j + 1 < (stage U.k).L := U.j_lt; omega)
  ext p
  simp only [RudinSeq.Section.end₀, mem_inter_iff, frontier_carrier]
  constructor
  · rintro ⟨⟨x, y, hx, hy, rfl⟩, ⟨q, hq, he⟩⟩
    have hxI : x ∈ Icc (U.i : ℝ) (U.j + 1) := by
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
    have := hinj (hlr hq) (hsub ⟨hxI, hy⟩) he
    subst this
    obtain ⟨⟨-, hq2⟩, -⟩ := hq
    rw [hc] at hq2
    rcases hx with rfl | rfl
    · exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
    · simp only at hq2; exfalso; linarith
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨_, y, Or.inl rfl, hy, rfl⟩, ⟨(U.i, y), ⟨⟨?_, ?_⟩, heights_subset_Icc U hy⟩, rfl⟩⟩
    · rw [hc]; linarith
    · rw [hc]; linarith

/-- The end of `U` towards `L_{j+1}` is the right edge `φ ({j + 1} × H)`. -/
theorem end₁_eq : U.end₁ = (stage U.k).φ '' ({(U.j : ℝ) + 1} ×ˢ heights U) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hinj := (stage U.k).emb.inj
  have hsub := box_subset_rect U subset_rfl (heights_subset_Icc U)
  have hlr : slink (U.j + 1) ⊆ rect (stage U.k).L := slink_subset_rect U.j_lt
  ext p
  simp only [RudinSeq.Section.end₁, mem_inter_iff, frontier_carrier]
  constructor
  · rintro ⟨⟨x, y, hx, hy, rfl⟩, ⟨q, hq, he⟩⟩
    have hxI : x ∈ Icc (U.i : ℝ) (U.j + 1) := by
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
    have := hinj (hlr hq) (hsub ⟨hxI, hy⟩) he
    subst this
    obtain ⟨⟨hq1, -⟩, -⟩ := hq
    push_cast at hq1
    rcases hx with rfl | rfl
    · exfalso; linarith
    · exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨_, y, Or.inr rfl, hy, rfl⟩,
      ⟨((U.j : ℝ) + 1, y), ⟨⟨?_, ?_⟩, heights_subset_Icc U hy⟩, rfl⟩⟩
    · push_cast; exact le_rfl
    · push_cast; linarith

end heights

/-- **Rudin 1.4 (b).** In the coordinates of the stage of `Γₖ`, `I` over the links `i … j` of a
section is `[i, j + 1] × H`, the section itself is `(i, j + 1) × H` and its ends are `{i} × H`
and `{j + 1} × H`, for a compact, nonempty, totally disconnected set of heights `H ⊆ (0, 1)`. -/
theorem section_prod (U : Section Q) :
    ∃ H : Set ℝ, IsCompact H ∧ H.Nonempty ∧ H ⊆ Ioo 0 1 ∧ IsTotallyDisconnected H ∧
      Q.I ∩ U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ H) ∧
      U.carrier = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ H) ∧
      closure U.carrier = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ H) ∧
      U.end₀ = (stage U.k).φ '' ({(U.i : ℝ)} ×ˢ H) ∧
      U.end₁ = (stage U.k).φ '' ({(U.j : ℝ) + 1} ×ˢ H) :=
  ⟨heights U, isCompact_heights U, heights_nonempty U, heights_subset_Ioo U,
    isTotallyDisconnected_heights U, I_inter_links U, carrier_eq U, closure_carrier U,
    end₀_eq U, end₁_eq U⟩

end Plane

end

end Erdos910.Rudin
