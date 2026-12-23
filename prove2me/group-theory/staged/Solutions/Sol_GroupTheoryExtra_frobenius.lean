import Mathlib

/-!
# Frobenius's theorem (1895)

If `n` divides the order of a finite group `G`, then `n` divides the number of solutions of
`x ^ n = 1` in `G`.

Proof (in the style of P. Hall): strong induction on `|G|`, and for fixed `G` downward
induction on the divisor `n`. Write `n = p^α m` with `p ∤ m` and `p n ∣ |G|`. Splitting each
solution into its `p`-part `y` and its `p'`-part `z ∈ C(y)` gives
`A(p n) - A(n) = ∑_{ord y = p^{α+1}} A(C(y), m)`. The sum is divisible by `p^α` (group the `y` by
the cyclic group they generate: `φ(p^{α+1})` generators each) and by `m` (group the `y` by
conjugacy class: a class of size `|G : C(y)|` contributes `|G : C(y)| · A(C(y), m)`, and either
`C(y) < G` and induction applies, or `y` is central and `A(G, m) = A(G/⟨y⟩, m)`).
-/

open Finset

namespace GroupTheoryExtra

variable {G : Type*} [Group G]

/-- The number of solutions of `x ^ n = 1`. -/
private noncomputable def solCount (G : Type*) [Group G] (n : ℕ) : ℕ := Nat.card {x : G // x ^ n = 1}

private theorem solCount_congr {H : Type*} [Group H] (e : G ≃* H) (n : ℕ) :
    solCount G n = solCount H n :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    simp [← map_pow, e.map_eq_one_iff])

/-- Only `gcd(n, |G|)` matters. -/
private theorem solCount_gcd [Finite G] (n : ℕ) : solCount G (n.gcd (Nat.card G)) = solCount G n := by
  unfold solCount
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    simp only [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff, orderOf_dvd_natCard x, and_true])

private theorem zpow_eq_self_of_pow_eq_one {g : G} {N : ℕ} (hg : g ^ N = 1) {a b : ℤ}
    (hab : N * a + b = 1) : g ^ b = g := by
  have h1 : g ^ ((N : ℤ) * a) = 1 := by rw [zpow_mul, zpow_natCast, hg, one_zpow]
  rw [show b = 1 - N * a by linarith, zpow_sub, zpow_one, h1, inv_one, mul_one]

/-- The fibre of the `s`-part map over `y`, identified with the `t`-solutions in `C(y)`. -/
private def fiberEquiv {s t : ℕ} {a b : ℤ} (hab : (s : ℤ) * a + t * b = 1) (y : G) (hy : y ^ s = 1) :
    {x : {x : G // x ^ (s * t) = 1} // x.1 ^ ((t : ℤ) * b) = y} ≃
      {z : Subgroup.centralizer {y} // z ^ t = 1} where
  toFun x := ⟨⟨x.1.1 ^ ((s : ℤ) * a), by
      obtain ⟨⟨x, -⟩, rfl⟩ := x
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact ((Commute.refl x).zpow_zpow _ _).eq⟩, by
      apply Subtype.ext
      simp only [Subgroup.coe_pow, Subgroup.coe_one]
      rw [← zpow_natCast, ← zpow_mul, show (s : ℤ) * a * t = ((s * t : ℕ) : ℤ) * a by push_cast; ring,
        zpow_mul, zpow_natCast, x.1.2, one_zpow]⟩
  invFun z := ⟨⟨y * z.1, by
      have hc : Commute y z.1 := (Subgroup.mem_centralizer_singleton_iff.mp z.1.2).symm
      have hz : (z.1 : G) ^ t = 1 := by simpa using congrArg Subtype.val z.2
      rw [hc.mul_pow, pow_mul, hy, one_pow, one_mul, mul_comm, pow_mul, hz, one_pow]⟩, by
      have hc : Commute y z.1 := (Subgroup.mem_centralizer_singleton_iff.mp z.1.2).symm
      have hz : (z.1 : G) ^ t = 1 := by simpa using congrArg Subtype.val z.2
      show (y * z.1) ^ ((t : ℤ) * b) = y
      rw [hc.mul_zpow, zpow_mul (z.1 : G), zpow_natCast, hz, one_zpow, mul_one]
      exact zpow_eq_self_of_pow_eq_one hy hab⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    show y * x.1.1 ^ ((s : ℤ) * a) = x.1.1
    obtain ⟨⟨x, -⟩, rfl⟩ := x
    rw [← zpow_add, add_comm, hab, zpow_one]
  right_inv z := by
    have hc : Commute y z.1 := (Subgroup.mem_centralizer_singleton_iff.mp z.1.2).symm
    have hz : (z.1 : G) ^ t = 1 := by simpa using congrArg Subtype.val z.2
    apply Subtype.ext; apply Subtype.ext
    show (y * z.1) ^ ((s : ℤ) * a) = z.1
    rw [hc.mul_zpow, zpow_mul y, zpow_natCast, hy, one_zpow, one_mul]
    exact zpow_eq_self_of_pow_eq_one hz (by linarith)

/-- Splitting a solution of `x ^ (s t) = 1` (coprime `s`, `t`) into its `s`-part `y` and its
`t`-part in `C(y)`. -/
private theorem solCount_mul [Fintype G] [DecidableEq G] {s t : ℕ} (h : s.Coprime t) :
    solCount G (s * t) =
      ∑ y : {y : G // y ^ s = 1}, solCount (Subgroup.centralizer {(y : G)}) t := by
  have hab : (s : ℤ) * s.gcdA t + t * s.gcdB t = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, h, Nat.cast_one]
  let P : {x : G // x ^ (s * t) = 1} → {y : G // y ^ s = 1} := fun x =>
    ⟨x.1 ^ ((t : ℤ) * s.gcdB t), by
      rw [← zpow_natCast, ← zpow_mul, show (t : ℤ) * s.gcdB t * s = ((s * t : ℕ) : ℤ) * s.gcdB t by
        push_cast; ring, zpow_mul, zpow_natCast, x.2, one_zpow]⟩
  unfold solCount
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.sigmaFiberEquiv P).symm,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun x => ?_).trans (fiberEquiv hab y.1 y.2))
  simp only [P, Subtype.ext_iff]

/-- Divisibility of a sum by grouping it into fibres of `π`, closed in `s`, on which `f` is
constant. -/
private theorem dvd_sum_of_fibers {α β : Type*} [Fintype α] [DecidableEq β] (s : Finset α) (π : α → β)
    (f : α → ℕ) (d : ℕ) (hs : ∀ y ∈ s, ∀ y', π y' = π y → y' ∈ s)
    (hf : ∀ y ∈ s, ∀ y', π y' = π y → f y' = f y)
    (h : ∀ y ∈ s, d ∣ Nat.card {y' // π y' = π y} * f y) : d ∣ ∑ y ∈ s, f y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image π) (g := π)
    (fun y hy => mem_image_of_mem π hy)]
  refine Finset.dvd_sum fun q hq => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
  rw [Finset.sum_congr rfl (g := fun _ => f y)
    (fun y' hy' => hf y hy y' (mem_filter.mp hy').2), sum_const, smul_eq_mul]
  have hcard : #({y' ∈ s | π y' = π y}) = Nat.card {y' // π y' = π y} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext y'
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact hs y hy y'
  rw [hcard]
  exact h y hy

/-- An element of order `k` generates the same cyclic group as exactly `φ k` elements. -/
private theorem card_zpowers_eq_zpowers [Finite G] (y : G) :
    Nat.card {y' : G // Subgroup.zpowers y' = Subgroup.zpowers y} = Nat.totient (orderOf y) := by
  classical
  have := Fintype.ofFinite G
  have key := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers y) (d := orderOf y)
    (by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers])
  rw [← key, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun y' => ⟨⟨y'.1, by
          exact y'.2.le (Subgroup.mem_zpowers _)⟩, by
        rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, y'.2, Nat.card_zpowers]⟩
      invFun := fun a => ⟨a.1.1, by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.1.2)
        rw [Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_coe, a.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Conjugacy class size times centralizer order is the group order. -/
private theorem card_isConj_mul_card_centralizer [Finite G] (y : G) :
    Nat.card {y' : G // IsConj y' y} * Nat.card (Subgroup.centralizer {y}) = Nat.card G := by
  have h1 : Nat.card (MulAction.orbit (ConjAct G) y) = Nat.card {y' : G // IsConj y' y} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun y' => ConjAct.mem_orbit_conjAct)
  have h2 : Nat.card (MulAction.stabilizer (ConjAct G) y) =
      Nat.card (Subgroup.centralizer {y}) := by
    rw [Subgroup.centralizer_eq_comap_stabilizer]
    exact Nat.card_congr (ConjAct.toConjAct.toEquiv.subtypeEquiv fun z => Iff.rfl).symm
  rw [← h1, ← h2, Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm, Subgroup.card_mul_index,
    Nat.card_congr ConjAct.toConjAct.toEquiv.symm]

/-- Conjugate elements have isomorphic centralizers. -/
private def centralizerConj (g y : G) :
    Subgroup.centralizer {y} ≃* Subgroup.centralizer {g * y * g⁻¹} where
  toFun z := ⟨g * z * g⁻¹, by
    have h := Subgroup.mem_centralizer_singleton_iff.mp z.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc g * z * g⁻¹ * (g * y * g⁻¹) = g * (z * y) * g⁻¹ := by group
      _ = g * (y * z) * g⁻¹ := by rw [h]
      _ = g * y * g⁻¹ * (g * z * g⁻¹) := by group⟩
  invFun z := ⟨g⁻¹ * z * g, by
    have h := Subgroup.mem_centralizer_singleton_iff.mp z.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc g⁻¹ * z * g * y = g⁻¹ * (z * (g * y * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * y * g⁻¹) * z) * g := by rw [h]
      _ = y * (g⁻¹ * z * g) := by group⟩
  left_inv z := by ext; simp [mul_assoc]
  right_inv z := by ext; simp [mul_assoc]
  map_mul' a b := by ext; simp [mul_assoc]

/-- Quotienting by a central subgroup of order prime to `m` does not change the number of
solutions of `x ^ m = 1`. -/
private theorem solCount_quotient_central [Finite G] {z : G} (hz : z ∈ Subgroup.center G) {m : ℕ}
    (hm : (orderOf z).Coprime m) [(Subgroup.zpowers z).Normal] :
    solCount G m = solCount (G ⧸ Subgroup.zpowers z) m := by
  have hcen : ∀ w ∈ Subgroup.zpowers z, ∀ g : G, Commute g w := fun w hw g =>
    (Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr hz hw) g)
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨(x.1 : G ⧸ Subgroup.zpowers z), by rw [← QuotientGroup.mk_pow, x.2]; rfl⟩)
    ⟨fun x x' hxx => ?_, fun q => ?_⟩)
  · have hmem : x.1⁻¹ * x'.1 ∈ Subgroup.zpowers z :=
      QuotientGroup.eq.mp (congrArg Subtype.val hxx)
    set w := x.1⁻¹ * x'.1 with hw
    have hx' : x'.1 = x.1 * w := by rw [hw, mul_inv_cancel_left]
    have hwm : w ^ m = 1 := by
      have := x'.2
      rw [hx', (hcen w hmem x.1).mul_pow, x.2, one_mul] at this
      exact this
    have hw1 : orderOf w = 1 := by
      apply Nat.eq_one_of_dvd_coprimes hm
      · exact orderOf_dvd_of_mem_zpowers hmem
      · exact orderOf_dvd_of_pow_eq_one hwm
    apply Subtype.ext
    rw [hx', orderOf_eq_one_iff.mp hw1, mul_one]
  · obtain ⟨q, hq⟩ := q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hxm : x ^ m ∈ Subgroup.zpowers z := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact hq
    have hcop : (Nat.card (Subgroup.zpowers z)).Coprime m := by rwa [Nat.card_zpowers]
    obtain ⟨w, hw⟩ := (powCoprime hcop).surjective ⟨(x ^ m)⁻¹, Subgroup.inv_mem _ hxm⟩
    have hw' : (w : G) ^ m = (x ^ m)⁻¹ := by
      simpa [powCoprime] using congrArg Subtype.val hw
    refine ⟨⟨x * w, ?_⟩, ?_⟩
    · rw [(hcen w w.2 x).mul_pow, hw', mul_inv_cancel]
    · apply Subtype.ext
      show ((x * w : G) : G ⧸ Subgroup.zpowers z) = x
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (w : G)).mpr w.2, mul_one]

private theorem solCount_card [Finite G] : solCount G (Nat.card G) = Nat.card G :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => pow_card_eq_one')

universe u

private theorem frobenius_aux (N : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = N →
    ∀ n, n ∣ N → n ∣ solCount G n := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro G _ _ hGN
  suffices H : ∀ k n, n ∣ N → N / n = k → n ∣ solCount G n from fun n hn => H _ n hn rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IHk =>
  intro n hn hk
  have hN0 : N ≠ 0 := hGN ▸ Nat.card_pos.ne'
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hN0 (Nat.eq_zero_of_zero_dvd hn)
  by_cases hnN : n = N
  · subst hnN
    rw [← hGN, solCount_card]
  have hnq : n * (N / n) = N := Nat.mul_div_cancel' hn
  have hq1 : N / n ≠ 1 := by
    intro h
    rw [h, mul_one] at hnq
    exact hnN hnq
  have hp : (N / n).minFac.Prime := Nat.minFac_prime hq1
  set p := (N / n).minFac with hpdef
  obtain ⟨r, hr⟩ := Nat.minFac_dvd (N / n)
  rw [← hpdef] at hr
  have hpn : p * n ∣ N := ⟨r, by rw [mul_comm p n, mul_assoc, ← hr, hnq]⟩
  have hqpos : 0 < N / n := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hn)
    (Nat.pos_of_ne_zero hn0)
  have hlt : N / (p * n) < k := by
    rw [mul_comm, ← Nat.div_div_eq_div_mul, ← hk]
    exact Nat.div_lt_self hqpos hp.one_lt
  have hApn : p * n ∣ solCount G (p * n) := IHk _ hlt (p * n) hpn rfl
  classical
  have := Fintype.ofFinite G
  set α := n.factorization p
  set m := n / p ^ α
  have hnm : p ^ α * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hmcop : p.Coprime m := Nat.coprime_ordCompl hp hn0
  have hmN : m ∣ N := (Dvd.intro_left _ hnm).trans hn
  let f : G → ℕ := fun y => solCount (Subgroup.centralizer {y}) m
  have hdec : ∀ j, solCount G (p ^ j * m) =
      ∑ y ∈ univ.filter (fun y : G => y ^ (p ^ j) = 1), f y := by
    intro j
    rw [solCount_mul (Nat.Coprime.pow_left j hmcop)]
    exact (Finset.sum_subtype _ (fun y => by simp) f).symm
  have hsub : univ.filter (fun y : G => y ^ (p ^ α) = 1) ⊆
      univ.filter (fun y : G => y ^ (p ^ (α + 1)) = 1) := by
    intro y
    simp only [mem_filter, mem_univ, true_and]
    intro h
    rw [pow_succ, pow_mul, h, one_pow]
  set Y := univ.filter (fun y : G => y ^ (p ^ (α + 1)) = 1) \
    univ.filter (fun y : G => y ^ (p ^ α) = 1) with hY
  have hsplit : solCount G (p * n) = ∑ y ∈ Y, f y + solCount G n := by
    rw [← hnm, ← mul_assoc, ← pow_succ', hdec, hdec, Finset.sum_sdiff hsub]
  have hmemY : ∀ y, y ∈ Y ↔ orderOf y = p ^ (α + 1) := by
    intro y
    simp only [hY, mem_sdiff, mem_filter, mem_univ, true_and, ← orderOf_dvd_iff_pow_eq_one]
    constructor
    · rintro ⟨h1, h2⟩
      exact Nat.eq_prime_pow_of_dvd_least_prime_pow hp h2 h1
    · intro h
      rw [h]
      refine ⟨dvd_rfl, fun h' => ?_⟩
      have h1 := Nat.le_of_dvd (pow_pos hp.pos _) h'
      have h2 : p ^ α < p ^ (α + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
  -- the `p`-part of the divisibility: group by generated cyclic subgroup
  have hS1 : p ^ α ∣ ∑ y ∈ Y, f y := by
    apply dvd_sum_of_fibers Y (fun y => Subgroup.zpowers y) f
    · intro y hy y' h
      rw [hmemY] at hy ⊢
      rw [← Nat.card_zpowers, h, Nat.card_zpowers, hy]
    · intro y hy y' h
      have hC : Subgroup.centralizer {y'} = Subgroup.centralizer {y} := by
        ext z
        simp only [Subgroup.mem_centralizer_singleton_iff]
        constructor
        · intro hz
          obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (h.ge (Subgroup.mem_zpowers y))
          rw [← hi]
          exact (Commute.zpow_right (a := z) (b := y') hz i).eq
        · intro hz
          obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (h.le (Subgroup.mem_zpowers y'))
          rw [← hi]
          exact (Commute.zpow_right (a := z) (b := y) hz i).eq
      show solCount _ m = solCount _ m
      rw [hC]
    · intro y hy
      rw [card_zpowers_eq_zpowers, (hmemY y).mp hy, Nat.totient_prime_pow_succ hp]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _
  -- the `p'`-part: group by conjugacy class
  have hS2 : m ∣ ∑ y ∈ Y, f y := by
    apply dvd_sum_of_fibers Y ConjClasses.mk f
    · intro y hy y' h
      obtain ⟨c, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
      rw [hmemY] at hy ⊢
      rw [← hy]
      exact ((MulAut.conj c).orderOf_eq y').symm
    · intro y hy y' h
      obtain ⟨c, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
      exact solCount_congr (centralizerConj c y') m
    · intro y hy
      have hc : Nat.card {y' // ConjClasses.mk y' = ConjClasses.mk y} =
          Nat.card {y' // IsConj y' y} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun _ => ConjClasses.mk_eq_mk_iff_isConj)
      rw [hc]
      have hcc := card_isConj_mul_card_centralizer y
      rw [hGN] at hcc
      by_cases hC : Nat.card (Subgroup.centralizer {y}) < N
      · have hih := IH _ hC (Subgroup.centralizer {y}) rfl
          (m.gcd (Nat.card (Subgroup.centralizer {y}))) (Nat.gcd_dvd_right _ _)
        rw [solCount_gcd] at hih
        have h2 : m ∣ Nat.card {y' // IsConj y' y} *
            m.gcd (Nat.card (Subgroup.centralizer {y})) := by
          rw [← Nat.gcd_mul_left]
          exact Nat.dvd_gcd (dvd_mul_left m _) (hcc ▸ hmN)
        exact h2.trans (Nat.mul_dvd_mul_left _ hih)
      · have hle : Nat.card (Subgroup.centralizer {y}) ≤ N :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Dvd.intro_left _ hcc)
        have hCN : Nat.card (Subgroup.centralizer {y}) = N := le_antisymm hle (not_lt.mp hC)
        have hc1 : Nat.card {y' // IsConj y' y} = 1 := by
          rw [hCN] at hcc
          exact (Nat.mul_eq_right hN0).mp hcc
        rw [hc1, one_mul]
        have htop : Subgroup.centralizer {y} = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (hCN.trans hGN.symm)
        have hcen : y ∈ Subgroup.center G :=
          Set.singleton_subset_iff.mp (Subgroup.centralizer_eq_top_iff_subset.mp htop)
        have hfy : f y = solCount G m :=
          solCount_congr ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv) m
        have : (Subgroup.zpowers y).Normal := ⟨fun w hw g => by
          rw [Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr hcen hw) g,
            mul_inv_cancel_right]
          exact hw⟩
        have hord : orderOf y = p ^ (α + 1) := (hmemY y).mp hy
        have hcop : (orderOf y).Coprime m := hord ▸ Nat.Coprime.pow_left _ hmcop
        rw [hfy, solCount_quotient_central hcen hcop]
        have hcardQ : Nat.card (G ⧸ Subgroup.zpowers y) * p ^ (α + 1) = N := by
          rw [← hord, ← Nat.card_zpowers, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, hGN]
        apply IH _ _ (G ⧸ Subgroup.zpowers y) rfl m
        · exact (Nat.Coprime.pow_left (α + 1) hmcop).symm.dvd_of_dvd_mul_right (hcardQ ▸ hmN)
        · rw [← hcardQ]
          exact lt_mul_of_one_lt_right Nat.card_pos (Nat.one_lt_pow (by omega) hp.one_lt)
  have hS : n ∣ ∑ y ∈ Y, f y :=
    hnm ▸ Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left α hmcop) hS1 hS2
  have hA : n ∣ solCount G (p * n) := (Dvd.intro_left p rfl).trans hApn
  rw [hsplit] at hA
  exact (Nat.dvd_add_right hS).mp hA

/-- **Frobenius's theorem (1895).** If `n` divides the order of a finite group `G`, then `n`
divides the number of solutions of `x ^ n = 1` in `G`. -/
private theorem frobenius {G : Type*} [Group G] [Finite G] {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ Nat.card {x : G // x ^ n = 1} :=
  frobenius_aux _ G rfl n hn

/-- **Frobenius's theorem, general form.** For every `n`, `gcd(n, |G|)` divides the number of
solutions of `x ^ n = 1`. -/
private theorem frobenius_gcd {G : Type*} [Group G] [Finite G] (n : ℕ) :
    n.gcd (Nat.card G) ∣ Nat.card {x : G // x ^ n = 1} := by
  have h := frobenius (G := G) (Nat.gcd_dvd_right n (Nat.card G))
  have e := solCount_gcd (G := G) n
  unfold solCount at e
  rwa [e] at h

end GroupTheoryExtra

theorem solution {G : Type*} [Group G] [Finite G] {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ Nat.card {x : G // x ^ n = 1} :=
  GroupTheoryExtra.frobenius hn
