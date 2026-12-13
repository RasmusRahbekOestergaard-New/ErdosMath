import Mathlib

/-!
# The augmented-rank criterion: combinatorial core

A square-free monomial ideal `I ⊆ K[x₁, …, xₙ]` is given by a finite family `E` of subsets of
`Fin n` (the supports of its square-free monomial generators). For an exponent vector
`a : Fin n → ℕ`:

* `x^a ∈ I^t` iff some product of `t` generators divides `x^a` (`PowMem E t a`);
* `x^a ∈ I^(t)` iff `∑_{i ∈ C} aᵢ ≥ t` for every vertex cover `C` of `E` (`SymbMem E t a`).

The bridge to actual ideals of `MvPolynomial (Fin n) K` is in `AugmentedRank.Ideal`.
-/

open Finset

namespace AugmentedRank

variable {n : ℕ}

/-- The exponent vector of the square-free monomial `∏_{i ∈ e} xᵢ`. -/
def ind (e : Finset (Fin n)) : Fin n → ℕ := fun i => if i ∈ e then 1 else 0

lemma ind_le_one (e : Finset (Fin n)) (i : Fin n) : ind e i ≤ 1 := by
  unfold ind; split_ifs <;> simp

/-- The coordinatewise ceiling of half, `H(v)ᵢ = ⌈vᵢ / 2⌉`. -/
def half (v : Fin n → ℕ) : Fin n → ℕ := fun i => (v i + 1) / 2

lemma half_mono {v w : Fin n → ℕ} (h : v ≤ w) : half v ≤ half w := fun i => by
  have : v i ≤ w i := h i; show (v i + 1) / 2 ≤ (w i + 1) / 2; omega

variable (E : Finset (Finset (Fin n)))

/-- `x^a ∈ I^t`: some product of `t` generators of `I` (repetitions allowed) divides `x^a`. -/
def PowMem (t : ℕ) (a : Fin n → ℕ) : Prop :=
  ∃ P : Multiset (Finset (Fin n)), (∀ e ∈ P, e ∈ E) ∧ Multiset.card P = t ∧ (P.map ind).sum ≤ a

/-- `C` is a vertex cover (transversal) of the family `E`. -/
def IsCover (C : Finset (Fin n)) : Prop := ∀ e ∈ E, ∃ i ∈ e, i ∈ C

/-- `x^a ∈ I^(t)`: every vertex cover has `a`-weight at least `t`. -/
def SymbMem (t : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ C, IsCover E C → t ≤ ∑ i ∈ C, a i

variable {E}

lemma powMem_zero (a : Fin n → ℕ) : PowMem E 0 a :=
  ⟨0, by simp, by simp, by simp⟩

lemma PowMem.mono {t : ℕ} {a b : Fin n → ℕ} (h : PowMem E t a) (hab : a ≤ b) : PowMem E t b := by
  obtain ⟨P, hP, hc, hs⟩ := h
  exact ⟨P, hP, hc, hs.trans hab⟩

lemma PowMem.add {s t : ℕ} {a b : Fin n → ℕ} (h₁ : PowMem E s a) (h₂ : PowMem E t b) :
    PowMem E (s + t) (a + b) := by
  obtain ⟨P, hP, hc, hs⟩ := h₁
  obtain ⟨Q, hQ, hc', hs'⟩ := h₂
  refine ⟨P + Q, fun e he => ?_, by simp [hc, hc'], ?_⟩
  · rcases Multiset.mem_add.1 he with h | h
    exacts [hP e h, hQ e h]
  · simpa using add_le_add hs hs'

lemma PowMem.nsmul {t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) (m : ℕ) :
    PowMem E (m * t) (m • a) := by
  induction m with
  | zero => simpa using powMem_zero (E := E) 0
  | succ m ih => simpa [Nat.succ_mul, add_smul] using ih.add h

lemma PowMem.of_succ {t : ℕ} {a : Fin n → ℕ} (h : PowMem E (t + 1) a) : PowMem E t a := by
  obtain ⟨P, hP, hc, hs⟩ := h
  obtain ⟨e, P', rfl⟩ : ∃ e P', P = e ::ₘ P' := by
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card P)
    exact ⟨e, _, (Multiset.cons_erase he).symm⟩
  refine ⟨P', fun x hx => hP x (Multiset.mem_cons_of_mem hx), by simpa using hc, ?_⟩
  simp only [Multiset.map_cons, Multiset.sum_cons] at hs
  exact le_trans le_add_self hs

lemma PowMem.of_le {s t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) (hst : s ≤ t) : PowMem E s a := by
  induction t with
  | zero => simpa [Nat.le_zero.1 hst] using h
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le hst with h' | rfl
    · exact ih h.of_succ (by omega)
    · exact h

lemma powMem_one {e : Finset (Fin n)} (he : e ∈ E) : PowMem E 1 (ind e) :=
  ⟨{e}, by simpa using he, by simp, by simp⟩

lemma PowMem.sum {ι : Type*} (S : Finset ι) (t : ι → ℕ) (b : ι → Fin n → ℕ)
    (h : ∀ i ∈ S, PowMem E (t i) (b i)) : PowMem E (∑ i ∈ S, t i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using powMem_zero (E := E) 0
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma SymbMem.of_le {s t : ℕ} {a : Fin n → ℕ} (h : SymbMem E t a) (hst : s ≤ t) :
    SymbMem E s a := fun C hC => hst.trans (h C hC)

/-- The easy inclusion `I^t ⊆ I^(t)`. -/
lemma PowMem.symbMem {t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) : SymbMem E t a := by
  classical
  intro C hC
  obtain ⟨P, hP, rfl, hs⟩ := h
  calc Multiset.card P = (P.map fun e => 1).sum := by simp
    _ ≤ (P.map fun e => ∑ i ∈ C, ind e i).sum := by
        apply Multiset.sum_map_le_sum_map
        intro e he
        obtain ⟨i, hie, hiC⟩ := hC e (hP e he)
        exact (show 1 ≤ ind e i by simp [ind, hie]).trans
          (single_le_sum (f := fun i => ind e i) (fun _ _ => Nat.zero_le _) hiC)
    _ = ∑ i ∈ C, (P.map ind).sum i := by
        clear hP hs
        induction P using Multiset.induction_on with
        | empty => simp
        | cons e P ih => simp [ih, Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ C, a i := sum_le_sum fun i _ => hs i

/-! ## From the halving property to all powers

This replaces the splitting criterion of Montaño and Núñez-Betancourt (their Theorem 4.5 together
with Herzog–Hibi–Trung–Zheng, Corollary 1.6) by a direct combinatorial argument. -/

/-- Halving property: `x^{2b} ∈ I^{2q+1} ⇒ x^b ∈ I^{q+1}`. -/
def Halving (E : Finset (Finset (Fin n))) : Prop :=
  ∀ (q : ℕ) (b : Fin n → ℕ), PowMem E (2 * q + 1) (2 • b) → PowMem E (q + 1) b

/-- Halving gives that the "order" function is homogeneous: if `x^a ∈ I^m` and
`x^{Na} ∈ I^{Nm+1}`, then `x^a ∈ I^{m+1}`. (This is reducedness of `gr_I R` on monomials.) -/
lemma Halving.homogeneous (hH : Halving E) {a : Fin n → ℕ} {m N : ℕ} (_hN : 0 < N)
    (h₁ : PowMem E m a) (h₂ : PowMem E (N * m + 1) (N • a)) : PowMem E (m + 1) a := by
  have key : ∀ e : ℕ, PowMem E (2 ^ e * m + 1) (2 ^ e • a) → PowMem E (m + 1) a := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      intro h
      apply ih
      apply hH
      have h1 : 2 * (2 ^ e * m) + 1 = 2 ^ (e + 1) * m + 1 := by ring
      have h2 : (2 • (2 ^ e • a)) = 2 ^ (e + 1) • a := by rw [smul_smul]; ring_nf
      rw [h1, h2]; exact h
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ N = N + d := ⟨2 ^ N - N, by have := Nat.lt_two_pow_self (n := N); omega⟩
  apply key N
  have := h₂.add (h₁.nsmul d)
  rw [hd, add_smul]
  convert this using 1
  ring

/-- **Mengerian lemma.** If the order function is homogeneous, then `I^(t) = I^t` for all `t`.

Proof: strong induction on `∑ aᵢ`. Let `j < k` be maximal with `x^a ∈ I^j`. If removing one unit
of some coordinate drops `x^a` out of `I^j`, induction gives a light cover. Otherwise, adding up
packings of `j` edges in each `a - eᵢ` (over the support `S` of `a`) and one edge inside `S`
gives `|S| j + 1` edges in `|S| a`, contradicting homogeneity. -/
theorem symbMem_imp_powMem_of_homogeneous
    (hom : ∀ (a : Fin n → ℕ) (m N : ℕ), 0 < N → PowMem E m a → PowMem E (N * m + 1) (N • a) →
      PowMem E (m + 1) a) :
    ∀ (a : Fin n → ℕ) (k : ℕ), SymbMem E k a → PowMem E k a := by
  classical
  intro a
  induction hs : ∑ i, a i using Nat.strong_induction_on generalizing a with
  | _ s IH =>
  intro k
  induction k with
  | zero => intro _; exact powMem_zero a
  | succ j ihk =>
  intro hk
  have hj : PowMem E j a := ihk (hk.of_le (Nat.le_succ j))
  by_contra hne
  by_cases hA : ∃ i, 0 < a i ∧ ¬ PowMem E j (a - (Pi.single i 1 : Fin n → ℕ))
  · obtain ⟨i, hai, hni⟩ := hA
    have hlt : ∑ x, (a - (Pi.single i 1 : Fin n → ℕ)) x < s := by
      have hle : a - (Pi.single i 1 : Fin n → ℕ) ≤ a := tsub_le_self
      have : ∑ x, (a - (Pi.single i 1 : Fin n → ℕ)) x < ∑ x, a x := by
        apply Finset.sum_lt_sum (fun x _ => hle x)
        exact ⟨i, mem_univ _, by simp; omega⟩
      omega
    have hns : ¬ SymbMem E j (a - (Pi.single i 1 : Fin n → ℕ)) := fun h => hni (IH _ hlt _ rfl j h)
    simp only [SymbMem, not_forall, not_le] at hns
    obtain ⟨C, hC, hlt'⟩ := hns
    have h1 := hk C hC
    have h2 : ∑ x ∈ C, a x ≤ ∑ x ∈ C, (a - (Pi.single i 1 : Fin n → ℕ)) x + 1 := by
      have : ∑ x ∈ C, a x ≤ ∑ x ∈ C, ((a - (Pi.single i 1 : Fin n → ℕ)) x + (Pi.single i 1 : Fin n → ℕ) x) :=
        sum_le_sum fun x _ => by simp only [Pi.sub_apply]; omega
      rw [sum_add_distrib] at this
      refine this.trans (Nat.add_le_add_left ?_ _)
      rw [Finset.sum_pi_single']; split_ifs <;> simp
    omega
  · push Not at hA
    set S := univ.filter (fun i => 0 < a i) with hS
    by_cases hC : IsCover E (univ.filter fun i => a i = 0)
    · have := hk _ hC
      rw [sum_eq_zero (fun i hi => (mem_filter.1 hi).2)] at this
      omega
    · simp only [IsCover, not_forall, not_exists, not_and, mem_filter, mem_univ, true_and] at hC
      obtain ⟨e, heE, he⟩ := hC
      have heS : ∀ i ∈ e, 0 < a i := fun i hi => Nat.pos_of_ne_zero (he i hi)
      -- the sum of the packings
      have hsum : PowMem E (∑ i ∈ S, j) (∑ i ∈ S, (a - (Pi.single i 1 : Fin n → ℕ))) :=
        PowMem.sum S _ _ fun i hi => hA i (mem_filter.1 hi).2
      have htot := hsum.add (powMem_one heE)
      have hvec : ∑ i ∈ S, (a - (Pi.single i 1 : Fin n → ℕ)) + ind e ≤ S.card • a := by
        intro x
        simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hx : ∑ i ∈ S, (a x - (Pi.single i 1 : Fin n → ℕ) x) + ∑ i ∈ S,
            (Pi.single i 1 : Fin n → ℕ) x = S.card * a x := by
          rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
          refine sum_congr rfl fun i hi => ?_
          have := (mem_filter.1 hi).2
          by_cases hix : x = i
          · subst hix; simp; omega
          · simp [hix]
        have hind : ind e x ≤ ∑ i ∈ S, (Pi.single i 1 : Fin n → ℕ) x := by
          have : ∑ i ∈ S, (Pi.single i 1 : Fin n → ℕ) x = if x ∈ S then 1 else 0 := by
            rw [show (fun i => (Pi.single i 1 : Fin n → ℕ) x) = fun i => (Pi.single x 1 :
              Fin n → ℕ) i from funext fun i => by simp [Pi.single_apply, eq_comm]]
            exact Finset.sum_pi_single' x 1 S
          rw [this]
          unfold ind
          split_ifs with h1 h2 <;> simp_all
        omega
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · -- `S = ∅`, so `e = ∅` and `x^a ∈ I^{j+1}` directly
        have he0 : e = ∅ := by
          rw [Finset.card_eq_zero] at h0
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro hi
          have : i ∈ S := mem_filter.2 ⟨mem_univ _, heS i hi⟩
          simp [h0] at this
        apply hne
        have := hj.add (powMem_one heE)
        have h0' : ind (∅ : Finset (Fin n)) = 0 := funext fun _ => by simp [ind]
        rwa [he0, h0', add_zero] at this
      · apply hne
        refine hom a j S.card hpos hj ?_
        rw [sum_const, smul_eq_mul] at htot
        exact htot.mono hvec

/-- Halving implies `I^(t) = I^t` for every `t`. -/
theorem Halving.symbMem_imp_powMem (hH : Halving E) :
    ∀ (a : Fin n → ℕ) (k : ℕ), SymbMem E k a → PowMem E k a :=
  symbMem_imp_powMem_of_homogeneous fun _ _ _ hN h₁ h₂ => hH.homogeneous hN h₁ h₂

end AugmentedRank
