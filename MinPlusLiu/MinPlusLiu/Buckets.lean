/-
Lemma 2.3 (Buckets): the recovery step.

* `moment_identity`: `M₀M₂ − M₁² = ∑_{k<ℓ} c_k c_ℓ (u_k − u_ℓ)²`.
* `singleton_of_moments`: with nonnegative weights and distinct identifiers, `M₀ > 0` and
  `M₀M₂ = M₁²` mean exactly one name is present; its weight is `M₀` and its identifier `M₁/M₀`.
* `exists_singleton_of_expansion`: «Every nonempty remaining set has a singleton since otherwise
  each occupied position would use at least two of the `qs` incidences.»
* `peel`: repeated singleton removal recovers the whole support.
-/
import Mathlib

namespace MinPlusLiu

open Finset

variable {ι : Type*}

/-- The three moments of a bucket. -/
def M0 (s : Finset ι) (c : ι → ℤ) : ℤ := ∑ k ∈ s, c k
def M1 (s : Finset ι) (c u : ι → ℤ) : ℤ := ∑ k ∈ s, c k * u k
def M2 (s : Finset ι) (c u : ι → ℤ) : ℤ := ∑ k ∈ s, c k * u k ^ 2

/-- Twice the identity of Lemma 2.3, as a sum over ordered pairs. -/
theorem two_moment_identity (s : Finset ι) (c u : ι → ℤ) :
    2 * (M0 s c * M2 s c u - M1 s c u ^ 2) =
      ∑ k ∈ s, ∑ l ∈ s, c k * c l * (u k - u l) ^ 2 := by
  have e : ∀ k l, c k * c l * (u k - u l) ^ 2 =
      (c k * u k ^ 2) * c l + c k * (c l * u l ^ 2) - 2 * ((c k * u k) * (c l * u l)) :=
    fun k l => by ring
  rw [sum_congr rfl fun k _ => sum_congr rfl fun l _ => e k l]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  unfold M0 M1 M2
  ring

/-- Lemma 2.3: `M₀M₂ − M₁² = ∑_{k<ℓ} c_k c_ℓ (u_k − u_ℓ)²`. -/
theorem moment_identity [LinearOrder ι] (s : Finset ι) (c u : ι → ℤ) :
    M0 s c * M2 s c u - M1 s c u ^ 2 =
      ∑ k ∈ s, ∑ l ∈ s.filter (k < ·), c k * c l * (u k - u l) ^ 2 := by
  have h2 := two_moment_identity s c u
  -- split ordered pairs into `k < l`, `k = l` and `l < k`
  have hsplit : ∑ k ∈ s, ∑ l ∈ s, c k * c l * (u k - u l) ^ 2 =
      2 * ∑ k ∈ s, ∑ l ∈ s.filter (k < ·), c k * c l * (u k - u l) ^ 2 := by
    have : ∀ k ∈ s, ∑ l ∈ s, c k * c l * (u k - u l) ^ 2 =
        ∑ l ∈ s.filter (k < ·), c k * c l * (u k - u l) ^ 2 +
          ∑ l ∈ s.filter (· < k), c k * c l * (u k - u l) ^ 2 := by
      intro k _
      rw [← sum_filter_add_sum_filter_not s (k < ·)]
      congr 1
      rw [← sum_filter_add_sum_filter_not (s.filter fun l => ¬ k < l) (· < k)]
      have e1 : (s.filter fun l => ¬ k < l).filter (· < k) = s.filter (· < k) := by
        ext l; simp only [mem_filter, not_lt]; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.le⟩, h3⟩
      rw [e1]
      have e2 : ∑ l ∈ (s.filter fun l => ¬ k < l).filter (fun l => ¬ l < k),
          c k * c l * (u k - u l) ^ 2 = 0 := by
        refine sum_eq_zero fun l hl => ?_
        simp only [mem_filter, not_lt] at hl
        have : l = k := le_antisymm hl.1.2 hl.2
        subst this; ring
      rw [e2, add_zero]
    rw [sum_congr rfl this, sum_add_distrib, two_mul]
    congr 1
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, l⟩ h; simp only [mem_sigma, mem_filter] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
    · rintro ⟨k, l⟩ h; simp only [mem_sigma, mem_filter] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
    · rintro ⟨k, l⟩ _; rfl
    · rintro ⟨k, l⟩ _; rfl
    · rintro ⟨k, l⟩ _; ring
  rw [hsplit] at h2
  linarith

/-- Lemma 2.3, «recognize a singleton by `M₀ > 0` and `M₀M₂ − M₁² = 0`. Recover the positive
identifier `u_k = M₁/M₀` and its full weight `c_k = M₀`.» -/
theorem singleton_of_moments (s : Finset ι) (c u : ι → ℤ) (hc : ∀ k ∈ s, 0 ≤ c k)
    (hu : Set.InjOn u s) (h0 : 0 < M0 s c) (h2 : M0 s c * M2 s c u = M1 s c u ^ 2) :
    ∃ k ∈ s, c k = M0 s c ∧ u k * M0 s c = M1 s c u ∧ ∀ l ∈ s, l ≠ k → c l = 0 := by
  classical
  have hsum := two_moment_identity s c u
  rw [h2, sub_self, mul_zero] at hsum
  have hnn : ∀ k ∈ s, ∀ l ∈ s, 0 ≤ c k * c l * (u k - u l) ^ 2 := fun k hk l hl =>
    mul_nonneg (mul_nonneg (hc k hk) (hc l hl)) (sq_nonneg _)
  have hzero : ∀ k ∈ s, ∀ l ∈ s, c k * c l * (u k - u l) ^ 2 = 0 := by
    intro k hk l hl
    have hk' := (sum_eq_zero_iff_of_nonneg fun k hk => sum_nonneg (hnn k hk)).1 hsum.symm k hk
    exact (sum_eq_zero_iff_of_nonneg (hnn k hk)).1 hk' l hl
  obtain ⟨k, hk, hck⟩ : ∃ k ∈ s, 0 < c k := by
    by_contra h
    push Not at h
    have : M0 s c ≤ 0 := sum_nonpos h
    omega
  have hother : ∀ l ∈ s, l ≠ k → c l = 0 := by
    intro l hl hne
    have h := hzero k hk l hl
    have hd : u k - u l ≠ 0 := sub_ne_zero.mpr fun e => hne (hu hl hk e.symm)
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · omega
      · exact h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hd
  have hM0 : M0 s c = c k := by
    unfold M0; rw [sum_eq_single_of_mem k hk fun l hl hne => hother l hl hne]
  have hM1 : M1 s c u = c k * u k := by
    unfold M1; rw [sum_eq_single_of_mem k hk fun l hl hne => by rw [hother l hl hne, zero_mul]]
  refine ⟨k, hk, hM0.symm, ?_, hother⟩
  rw [hM0, hM1, mul_comm]

/-- Lemma 2.3, last paragraph: if a family of incidences, mapped to positions, occupies more than
half as many positions as there are incidences, some position carries exactly one incidence. -/
theorem exists_singleton_of_expansion {β : Type*} [DecidableEq β] (T : Finset ι) (f : ι → β)
    (hexp : T.card < 2 * (T.image f).card) :
    ∃ b ∈ T.image f, (T.filter (f · = b)).card = 1 := by
  by_contra h
  push Not at h
  have hge : ∀ b ∈ T.image f, 2 ≤ (T.filter (f · = b)).card := by
    intro b hb
    have hpos : 0 < (T.filter (f · = b)).card := by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      exact card_pos.2 ⟨a, by simp [ha]⟩
    have := h b hb
    omega
  have hcard : T.card = ∑ b ∈ T.image f, (T.filter (f · = b)).card :=
    card_eq_sum_card_image f T
  have : 2 * (T.image f).card ≤ T.card := by
    rw [hcard, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hge
  omega

/-- In the setting of Lemma 2.3: names `S` and `q` seeds, the name `a` at seed `α` occupies the
position `(α, bucket α a)`. If the `q|S|` incidences occupy more than `q|S|/2` positions, then some
position is hit by exactly one name. -/
theorem exists_singleton_bucket {σ β : Type*} [DecidableEq σ] [DecidableEq β] [DecidableEq ι]
    (S : Finset ι) (seeds : Finset σ) (bucket : σ → ι → β)
    (hexp : seeds.card * S.card < 2 * ((S ×ˢ seeds).image fun x => (x.2, bucket x.2 x.1)).card) :
    ∃ α ∈ seeds, ∃ a ∈ S, ∀ a' ∈ S, bucket α a' = bucket α a → a' = a := by
  have hT : (S ×ˢ seeds).card = seeds.card * S.card := by rw [card_product, mul_comm]
  obtain ⟨⟨α, B⟩, hb, h1⟩ := exists_singleton_of_expansion (S ×ˢ seeds)
    (fun x => (x.2, bucket x.2 x.1)) (by rw [hT]; exact hexp)
  obtain ⟨⟨a, α'⟩, hmem, he⟩ := mem_image.1 hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [mem_product] at hmem
  refine ⟨α', hmem.2, a, hmem.1, fun a' ha' heq => ?_⟩
  obtain ⟨x, hx⟩ := card_eq_one.1 h1
  have m1 : (a, α') ∈ (S ×ˢ seeds).filter fun y => (y.2, bucket y.2 y.1) = (α', bucket α' a) := by
    simp [hmem]
  have m2 : (a', α') ∈ (S ×ˢ seeds).filter fun y => (y.2, bucket y.2 y.1) =
      (α', bucket α' a) := by
    simp [ha', hmem.2, heq]
  rw [hx, mem_singleton] at m1 m2
  have := m2.trans m1.symm
  simpa using this

/-- Peeling: if every nonempty subset of the support has a position where it is a singleton,
names can be removed one at a time, each found as a singleton of what remains. This is the
termination and completeness of the queue in Lemma 2.3. -/
theorem peel {β : Type*} [DecidableEq ι] (pos : ι → Finset β)
    (hsing : ∀ R : Finset ι, R.Nonempty → ∃ a ∈ R, ∃ b ∈ pos a, ∀ a' ∈ R, b ∈ pos a' → a' = a) :
    ∀ R : Finset ι, ∃ l : List ι, l.Nodup ∧ l.toFinset = R ∧
      ∀ i (h : i < l.length), ∃ b ∈ pos (l.get ⟨i, h⟩),
        ∀ a' ∈ R, a' ∉ l.take i → b ∈ pos a' → a' = l.get ⟨i, h⟩ := by
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp, by simp, by simp⟩
    obtain ⟨a, ha, b, hb, huniq⟩ := hsing R hne
    obtain ⟨l, hnd, hset, hl⟩ := ih (R.erase a) (erase_ssubset ha)
    refine ⟨a :: l, ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun h => ?_, hnd⟩
      have : a ∈ l.toFinset := List.mem_toFinset.2 h
      rw [hset] at this; simp at this
    · rw [List.toFinset_cons, hset, insert_erase ha]
    · intro i hi
      rcases i with _ | i
      · exact ⟨b, hb, fun a' ha' _ hb' => huniq a' ha' hb'⟩
      · obtain ⟨b', hb', hu⟩ := hl i (by simpa using hi)
        refine ⟨b', by simpa using hb', fun a' ha' hnot hb'' => ?_⟩
        have hne' : a' ≠ a := fun e => hnot (by simp [e])
        refine (hu a' (mem_erase.2 ⟨hne', ha'⟩) (fun hm => hnot ?_) hb'').trans (by simp)
        simp [hm]

end MinPlusLiu

namespace MinPlusLiu

open Polynomial

/-- Lemma 2.3, «Fix an irreducible polynomial `E` of degree `d`»: over every finite field there is a
monic irreducible polynomial of every positive degree. The paper argues by counting the elements
of proper subfields; here the minimal polynomial of a primitive element of the degree-`d`
extension is used. -/
theorem exists_monic_irreducible (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k]
    [CharP k p] (d : ℕ) (hd : d ≠ 0) :
    ∃ E : k[X], E.Monic ∧ Irreducible E ∧ E.natDegree = d := by
  have : NeZero d := ⟨hd⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k (FiniteField.Extension k p d)
  have hint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly k α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  exact FiniteField.finrank_extension k p d

end MinPlusLiu
