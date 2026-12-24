/-
Lemma 2.3 (Buckets), the expansion bound: the Parvaresh–Vardy (Guruswami–Umans–Vadhan)
construction places any `s ≤ h^m` names into more than `qs/2` seed–bucket pairs.

Setting of the paper: names are polynomials `f` of degree below `d = deg E` over `F_q`, with `E`
irreducible; at seed `α ∈ F_q` the name `f` goes to the bucket `(f₀(α), …, f_{m−1}(α))`,
`fⱼ = f^{h^j} mod E`.

* `pv_expansion`: if `D + m(h−1)(d−1) ≤ q`, then `s` names occupy at least `D·s` pairs.
* `pv_expansion_half`: if `2m(h−1)(d−1) < q`, more than `qs/2` pairs are occupied.
* `pv_exists_singleton`: hence some name is alone in its bucket at some seed.
* `pv_peel`: hence every set of at most `h^m` names is recovered completely by peeling.

The proof follows the paper: a nonzero polynomial `Q(X, Y₀, …, Y_{m−1})` with `deg_X < D` and the `s`
monomials in the `Y`'s whose exponent vectors are the base-`h` digits of `0, …, s − 1` vanishes on
the occupied pairs; substituting `fⱼ(X)` gives a polynomial of degree below `q` vanishing at every
seed; after dividing out the common power of `E`, reduction modulo `E` gives a nonzero polynomial
of degree below `s` in one variable with the `s` distinct roots `f mod E`.
-/
import MinPlusLiu.Buckets

namespace MinPlusLiu

open Polynomial Finset

/-- Base-`h` digit number `j` of `i`. -/
def digit (h i j : ℕ) : ℕ := i / h ^ j % h

theorem sum_digit (h : ℕ) : ∀ m i, i < h ^ m → ∑ j : Fin m, digit h i j * h ^ (j : ℕ) = i := by
  intro m
  induction m with
  | zero => intro i hi; simp at hi; simp [hi]
  | succ m ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp at hi
    have hi' : i / h < h ^ m := by
      rw [Nat.div_lt_iff_lt_mul hh, ← pow_succ]; exact hi
    rw [Fin.sum_univ_succ]
    have e : ∀ j : Fin m, digit h i ((j.succ : Fin (m + 1)) : ℕ) * h ^ ((j.succ : Fin (m + 1)) : ℕ) =
        h * (digit h (i / h) j * h ^ (j : ℕ)) := by
      intro j
      simp only [Fin.val_succ, digit, pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ih _ hi']
    simp only [Fin.val_zero, digit, pow_zero, Nat.div_one, mul_one]
    exact Nat.mod_add_div i h

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Lemma 2.3: the bucket of the name `f` at the seed `α`, `(f₀(α), …, f_{m−1}(α))` with
`fⱼ = f^{h^j} mod E`. -/
noncomputable def pvBucket (E : F[X]) (h m : ℕ) (f : F[X]) (α : F) : Fin m → F :=
  fun j => (f ^ h ^ (j : ℕ) %ₘ E).eval α

/-- The seed–bucket pairs occupied by a set of names. -/
noncomputable def pvImage (E : F[X]) (h m : ℕ) (S : Finset F[X]) : Finset (F × (Fin m → F)) :=
  (S ×ˢ (univ : Finset F)).image fun x => (x.2, pvBucket E h m x.1 x.2)

omit [Fintype F] in
/-- «Divide out the common power of `E` from the coefficients in `X` while preserving these
polynomial identities.» -/
theorem exists_not_dvd_family {ι : Type*} {s : ℕ} (E : F[X]) (hEd : 0 < E.natDegree)
    (G : ι → Fin s → F[X]) (S : Finset ι) (c : Fin s → F[X]) (hc : c ≠ 0)
    (hrel : ∀ f ∈ S, ∑ i, c i * G f i = 0) :
    ∃ c' : Fin s → F[X], (∃ i, ¬ E ∣ c' i) ∧ ∀ f ∈ S, ∑ i, c' i * G f i = 0 := by
  classical
  have hE0 : E ≠ 0 := by rintro rfl; simp at hEd
  suffices H : ∀ N, ∀ c : Fin s → F[X], ∑ i, (c i).natDegree = N → c ≠ 0 →
      (∀ f ∈ S, ∑ i, c i * G f i = 0) →
      ∃ c' : Fin s → F[X], (∃ i, ¬ E ∣ c' i) ∧ ∀ f ∈ S, ∑ i, c' i * G f i = 0 from
    H _ c rfl hc hrel
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c hN hc hrel
  by_cases hall : ∀ i, E ∣ c i
  · choose d hd using hall
    have hd0 : d ≠ 0 := by
      intro h0; apply hc; funext i; rw [hd i, h0]; simp
    have hrel' : ∀ f ∈ S, ∑ i, d i * G f i = 0 := by
      intro f hf
      have := hrel f hf
      simp only [hd, mul_assoc, ← Finset.mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left hE0
    have hle : ∀ i, (d i).natDegree ≤ (c i).natDegree := by
      intro i
      by_cases h0 : d i = 0
      · rw [h0]; simp
      · rw [hd i, natDegree_mul hE0 h0]; omega
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hc
    have hlt₀ : (d i₀).natDegree < (c i₀).natDegree := by
      have h0 : d i₀ ≠ 0 := by intro h0; apply hi₀; rw [hd i₀, h0]; simp
      rw [hd i₀, natDegree_mul hE0 h0]; omega
    have hlt : ∑ i, (d i).natDegree < N := by
      rw [← hN]
      exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, mem_univ _, hlt₀⟩
    exact ih _ hlt d rfl hd0 hrel'
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact ⟨c, ⟨i, hi⟩, hrel⟩

private lemma coeff_sum_C_mul_X_pow {R : Type*} [CommRing R] {D : ℕ} (a : Fin D → R) (k : Fin D) :
    (∑ l : Fin D, C (a l) * X ^ (l : ℕ)).coeff k = a k := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl; rw [if_neg]; exact fun h => hl (Fin.ext h.symm)
  · simp

private lemma natDegree_sum_C_mul_X_pow_le {R : Type*} [CommRing R] {D : ℕ} (a : Fin D → R) :
    (∑ l : Fin D, C (a l) * X ^ (l : ℕ)).natDegree ≤ D - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := l.isLt; omega

/-- Lemma 2.3, expansion: «For any `s ≤ K` distinct names more than `qs/2` seed–bucket pairs are
occupied», in the general form: with `D + m(h−1)(d−1) ≤ q`, at least `D·s` pairs are occupied. -/
theorem pv_expansion (E : F[X]) (hEm : E.Monic) (hEi : Irreducible E) (h m D : ℕ) (hh : 0 < h)
    (S : Finset F[X]) (hS : ∀ f ∈ S, f.natDegree < E.natDegree) (hs : S.card ≤ h ^ m)
    (hq : D + m * (h - 1) * (E.natDegree - 1) ≤ Fintype.card F) :
    D * S.card ≤ (pvImage E h m S).card := by
  classical
  by_contra hlt
  push Not at hlt
  set s := S.card with hs_def
  set T := pvImage E h m S with hT
  set d := E.natDegree with hd_def
  have hE1 : E ≠ 1 := fun h1 => hEi.not_isUnit (h1 ▸ isUnit_one)
  have hdpos : 0 < d := hEi.natDegree_pos
  -- the monomial `∏ⱼ Yⱼ^{digit i j}`
  let mon : ℕ → (Fin m → F) → F := fun i y => ∏ j : Fin m, y j ^ digit h i j
  -- Step 1: a nonzero `Q` vanishing on the occupied pairs.
  let v : Fin s × Fin D → (↥T → F) := fun p t => t.1.1 ^ (p.2 : ℕ) * mon p.1 t.1.2
  have hnot : ¬ LinearIndependent F v := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at this
    rw [mul_comm] at hlt
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hnot
  let c : Fin s → F[X] := fun i => ∑ k : Fin D, C (g (i, k)) * X ^ (k : ℕ)
  have hc0 : c ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff i₀.2) (congrFun h0 i₀.1)
    simp only [c, coeff_sum_C_mul_X_pow, Pi.zero_apply, coeff_zero] at this
    exact hi₀ this
  have hcdeg : ∀ i, (c i).natDegree ≤ D - 1 := fun i => natDegree_sum_C_mul_X_pow_le _
  have hceval : ∀ i α, (c i).eval α = ∑ k : Fin D, g (i, k) * α ^ (k : ℕ) := by
    intro i α; simp [c, eval_finsetSum]
  -- Step 2: substituting `fⱼ(X)` gives the zero polynomial.
  let G : F[X] → Fin s → F[X] := fun f i => ∏ j : Fin m, (f ^ h ^ (j : ℕ) %ₘ E) ^ digit h i j
  have hGdeg : ∀ f i, (G f i).natDegree ≤ m * (h - 1) * (d - 1) := by
    intro f i
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ j : Fin m, ((f ^ h ^ (j : ℕ) %ₘ E) ^ digit h i j).natDegree
        ≤ ∑ _j : Fin m, (h - 1) * (d - 1) := by
          refine Finset.sum_le_sum fun j _ => (natDegree_pow_le).trans ?_
          have h1 : digit h i j ≤ h - 1 := by
            have := Nat.mod_lt (i / h ^ (j : ℕ)) hh; unfold digit; omega
          have h2 : (f ^ h ^ (j : ℕ) %ₘ E).natDegree ≤ d - 1 := by
            have := natDegree_modByMonic_lt (f ^ h ^ (j : ℕ)) hEm hE1; omega
          exact Nat.mul_le_mul h1 h2
      _ = m * (h - 1) * (d - 1) := by simp [mul_assoc]
  have hR : ∀ f ∈ S, ∑ i, c i * G f i = 0 := by
    intro f hf
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id
    · intro α
      have hmem : (α, pvBucket E h m f α) ∈ T := by
        rw [hT, pvImage]; exact mem_image.2 ⟨(f, α), by simp [hf], rfl⟩
      have := congrFun hg ⟨_, hmem⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        Fintype.sum_prod_type] at this
      simp only [id, eval_finsetSum, eval_mul, hceval, G, eval_prod, eval_pow]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mon, pvBucket]; ring
    · have hD : 0 < D := by
        rcases Nat.eq_zero_or_pos D with h0 | h0
        · rw [h0, zero_mul] at hlt; omega
        · exact h0
      calc (∑ i, c i * G f i).natDegree ≤ (D - 1) + m * (h - 1) * (d - 1) := by
            refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
            exact (natDegree_mul_le).trans (Nat.add_le_add (hcdeg i) (hGdeg f i))
        _ < Fintype.card F := by omega
  -- Step 3: divide out the common power of `E`.
  obtain ⟨c', ⟨i₁, hi₁⟩, hrel'⟩ := exists_not_dvd_family E hdpos G S c hc0 hR
  -- Step 4: reduce modulo `E`.
  have : Fact (Irreducible E) := ⟨hEi⟩
  let mk := AdjoinRoot.mk E
  have hmkG : ∀ f i, mk (G f i) = mk f ^ (i : ℕ) := by
    intro f i
    simp only [G, map_prod, map_pow]
    have e : ∀ j : Fin m, mk (f ^ h ^ (j : ℕ) %ₘ E) = mk f ^ h ^ (j : ℕ) := by
      intro j
      rw [← map_pow]
      apply AdjoinRoot.mk_eq_mk.2
      have := modByMonic_add_div (f ^ h ^ (j : ℕ)) E
      exact ⟨-(f ^ h ^ (j : ℕ) /ₘ E), by linear_combination this⟩
    simp only [e, ← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have := sum_digit h m i (lt_of_lt_of_le i.isLt hs)
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
  let P : (AdjoinRoot E)[X] := ∑ i : Fin s, C (mk (c' i)) * X ^ (i : ℕ)
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff i₁) h0
    simp only [P, coeff_sum_C_mul_X_pow, coeff_zero] at this
    exact hi₁ (AdjoinRoot.mk_eq_zero.1 this)
  have hPeval : ∀ f : ↥S, P.eval (mk f.1) = 0 := by
    intro f
    have := congrArg mk (hrel' f.1 f.2)
    simp only [map_sum, map_mul, hmkG, map_zero] at this
    simp [P, eval_finsetSum, this]
  have hinj : Function.Injective fun f : ↥S => mk f.1 := by
    intro f g hfg
    have hdvd := AdjoinRoot.mk_eq_mk.1 hfg
    have hlt' : (f.1 - g.1).natDegree < E.natDegree :=
      lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (hS _ f.2) (hS _ g.2))
    exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt hdvd hlt'))
  have hs1 : 0 < s := Fin.pos i₁
  apply hP0
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj hPeval
  rw [Fintype.card_coe]
  calc P.natDegree ≤ s - 1 := natDegree_sum_C_mul_X_pow_le _
    _ < s := by omega

/-- Lemma 2.3: if `2m(h−1)(d−1) < q`, any nonempty set of `s ≤ h^m` names occupies more than
`qs/2` seed–bucket pairs. -/
theorem pv_expansion_half (E : F[X]) (hEm : E.Monic) (hEi : Irreducible E) (h m : ℕ) (hh : 0 < h)
    (S : Finset F[X]) (hS : ∀ f ∈ S, f.natDegree < E.natDegree) (hs : S.card ≤ h ^ m)
    (hne : S.Nonempty) (hq : 2 * (m * (h - 1) * (E.natDegree - 1)) < Fintype.card F) :
    Fintype.card F * S.card < 2 * (pvImage E h m S).card := by
  set X := m * (h - 1) * (E.natDegree - 1)
  set q := Fintype.card F
  have key := pv_expansion E hEm hEi h m (q - X) hh S hS hs (by omega)
  have hs0 : 0 < S.card := hne.card_pos
  have h2 : q < 2 * (q - X) := by omega
  calc q * S.card < 2 * (q - X) * S.card := Nat.mul_lt_mul_of_pos_right h2 hs0
    _ = 2 * ((q - X) * S.card) := by ring
    _ ≤ 2 * (pvImage E h m S).card := Nat.mul_le_mul_left 2 key

/-- Lemma 2.3: in every nonempty set of at most `h^m` names some name is alone in its bucket at
some seed, provided `2m(h−1)(d−1) < q`. -/
theorem pv_exists_singleton (E : F[X]) (hEm : E.Monic) (hEi : Irreducible E) (h m : ℕ)
    (hh : 0 < h) (S : Finset F[X]) (hS : ∀ f ∈ S, f.natDegree < E.natDegree)
    (hs : S.card ≤ h ^ m) (hne : S.Nonempty)
    (hq : 2 * (m * (h - 1) * (E.natDegree - 1)) < Fintype.card F) :
    ∃ α : F, ∃ a ∈ S, ∀ a' ∈ S, pvBucket E h m a' α = pvBucket E h m a α → a' = a := by
  classical
  have hexp := pv_expansion_half E hEm hEi h m hh S hS hs hne hq
  obtain ⟨α, -, a, ha, hu⟩ := exists_singleton_bucket S (univ : Finset F)
    (fun α f => pvBucket E h m f α) (by rw [card_univ]; exact hexp)
  exact ⟨α, a, ha, hu⟩

/-- Lemma 2.3, «A queue of changed buckets, with the singleton test repeated at removal»: every set
`S` of at most `h^m` names can be ordered so that each name, when its turn comes, is alone in its
bucket at some seed among the names not yet removed. So peeling recovers all of `S`. -/
theorem pv_peel (E : F[X]) (hEm : E.Monic) (hEi : Irreducible E) (h m : ℕ) (hh : 0 < h)
    (S : Finset F[X]) (hS : ∀ f ∈ S, f.natDegree < E.natDegree) (hs : S.card ≤ h ^ m)
    (hq : 2 * (m * (h - 1) * (E.natDegree - 1)) < Fintype.card F) :
    ∃ l : List ↥S, l.Nodup ∧ l.toFinset = univ ∧ ∀ i (hi : i < l.length), ∃ α : F,
      ∀ a' : ↥S, a' ∉ l.take i →
        pvBucket E h m a'.1 α = pvBucket E h m (l.get ⟨i, hi⟩).1 α → a' = l.get ⟨i, hi⟩ := by
  classical
  let pos : ↥S → Finset (F × (Fin m → F)) := fun a => univ.image fun α => (α, pvBucket E h m a.1 α)
  have hsing : ∀ R : Finset ↥S, R.Nonempty →
      ∃ a ∈ R, ∃ b ∈ pos a, ∀ a' ∈ R, b ∈ pos a' → a' = a := by
    intro R hR
    let R' : Finset F[X] := R.map (Function.Embedding.subtype _)
    have hR'S : ∀ f ∈ R', f.natDegree < E.natDegree := by
      intro f hf
      obtain ⟨x, -, rfl⟩ := mem_map.1 hf
      exact hS _ x.2
    have hR'card : R'.card ≤ h ^ m := by
      rw [card_map]
      exact (card_le_univ R).trans (by rw [Fintype.card_coe]; exact hs)
    obtain ⟨α, a, ha, hu⟩ := pv_exists_singleton E hEm hEi h m hh R' hR'S hR'card
      (hR.map) hq
    obtain ⟨a0, ha0, rfl⟩ := mem_map.1 ha
    refine ⟨a0, ha0, (α, pvBucket E h m a0.1 α), mem_image.2 ⟨α, mem_univ _, rfl⟩, ?_⟩
    intro a' ha' hb
    obtain ⟨β, -, hβ⟩ := mem_image.1 hb
    simp only [Prod.mk.injEq] at hβ
    obtain ⟨rfl, hbk⟩ := hβ
    exact Subtype.ext (hu a'.1 (mem_map.2 ⟨a', ha', rfl⟩) hbk)
  obtain ⟨l, hnd, hset, hl⟩ := peel pos hsing univ
  refine ⟨l, hnd, hset, fun i hi => ?_⟩
  obtain ⟨b, hb, hu⟩ := hl i hi
  obtain ⟨α, -, rfl⟩ := mem_image.1 hb
  exact ⟨α, fun a' hnot hbk => hu a' (mem_univ _) hnot (mem_image.2 ⟨α, mem_univ _, by rw [hbk]⟩)⟩

end MinPlusLiu
