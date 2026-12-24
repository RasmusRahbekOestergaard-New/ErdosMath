import Mathlib

/-!
# Complements in a semidirect product and crossed homomorphisms

For a semidirect product `N ⋊[φ] G`, the complements of `N` are exactly the graphs of crossed
homomorphisms `f : G → N` (`f (g * h) = f g * φ g (f h)`), and two such complements are conjugate
iff the crossed homomorphisms differ by a principal one, `f₂ g = a * f₁ g * (φ g a)⁻¹`.
For abelian `N` this identifies conjugacy classes of complements with `H¹(G, N)`.
-/

namespace GroupCohomologyExtra
open SemidirectProduct

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- `H` is a complement of `N` in `N ⋊[φ] G` iff the projection to `G` is a bijection on `H`. -/
theorem isComplement_iff_bijective_right (H : Subgroup (N ⋊[φ] G)) :
    (inl : N →* N ⋊[φ] G).range.IsComplement' H ↔
      Function.Bijective (fun h : H => (h : N ⋊[φ] G).right) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  have key : ∀ g t : N ⋊[φ] G, g * t⁻¹ ∈ (inl : N →* N ⋊[φ] G).range ↔ t.right = g.right := by
    intro g t
    rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, rightHom_eq_right,
      mul_inv_eq_one, eq_comm]
  simp only [SetLike.mem_coe, key]
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun r => ?_⟩
    · obtain ⟨t, _, ht⟩ := h a
      exact (ht a rfl).trans (ht b hab.symm).symm
    · obtain ⟨t, ht, _⟩ := h (inr r)
      exact ⟨t, ht⟩
  · intro h g
    obtain ⟨t, ht⟩ := h.2 g.right
    exact ⟨t, ht, fun t' ht' => h.1 (ht'.trans ht.symm)⟩

/-- A crossed homomorphism sends `1` to `1`. -/
theorem crossedHom_map_one {f : G → N} (hf : ∀ g h, f (g * h) = f g * φ g (f h)) : f 1 = 1 := by
  have := hf 1 1
  simpa using this

/-- The graph of a crossed homomorphism is a complement of `N`. -/
theorem exists_complement_of_crossedHom (f : G → N) (hf : ∀ g h, f (g * h) = f g * φ g (f h)) :
    ∃ H : Subgroup (N ⋊[φ] G), (∀ x, x ∈ H ↔ x.left = f x.right) ∧
      (inl : N →* N ⋊[φ] G).range.IsComplement' H := by
  have h1 := crossedHom_map_one hf
  let H : Subgroup (N ⋊[φ] G) :=
    { carrier := {x | x.left = f x.right}
      one_mem' := by simp [h1]
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, mul_left, mul_right] at *
        rw [ha, hb, hf]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq, inv_left, inv_right] at *
        have := hf a.right⁻¹ a.right
        rw [inv_mul_cancel, h1] at this
        rw [ha, map_inv, eq_comm, ← mul_eq_one_iff_eq_inv, ← this] }
  refine ⟨H, fun x => Iff.rfl, (isComplement_iff_bijective_right H).2 ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only at hab
    have ha' : a.left = f a.right := ha
    have hb' : b.left = f b.right := hb
    exact Subtype.ext (SemidirectProduct.ext (by rw [ha', hb', hab]) hab)
  · intro r
    exact ⟨⟨⟨f r, r⟩, rfl⟩, rfl⟩

/-- Every complement of `N` is the graph of a unique crossed homomorphism. -/
theorem existsUnique_crossedHom_of_complement (H : Subgroup (N ⋊[φ] G))
    (hH : (inl : N →* N ⋊[φ] G).range.IsComplement' H) :
    ∃! f : G → N, (∀ g h, f (g * h) = f g * φ g (f h)) ∧ ∀ x, x ∈ H ↔ x.left = f x.right := by
  have hb := (isComplement_iff_bijective_right H).1 hH
  let e : H ≃ G := Equiv.ofBijective _ hb
  have he : ∀ r, ((e.symm r : H) : N ⋊[φ] G).right = r := fun r => e.apply_symm_apply r
  let f : G → N := fun r => ((e.symm r : H) : N ⋊[φ] G).left
  have hmem : ∀ x, x ∈ H ↔ x.left = f x.right := by
    intro x
    constructor
    · intro hx
      have : (⟨x, hx⟩ : H) = e.symm x.right := e.injective (by rw [e.apply_symm_apply]; rfl)
      simp only [f, ← this]
    · intro hx
      have : x = (e.symm x.right : N ⋊[φ] G) := SemidirectProduct.ext hx (he _).symm
      rw [this]; exact (e.symm x.right).2
  refine ⟨f, ⟨fun g h => ?_, hmem⟩, fun f' ⟨_, hf'⟩ => funext fun r => ?_⟩
  · have hm := H.mul_mem (e.symm g).2 (e.symm h).2
    rw [hmem, mul_left, mul_right, he, he] at hm
    exact hm.symm
  · have := (hf' _).1 (e.symm r).2
    rw [he] at this
    exact this.symm

/-- Graphs of crossed homomorphisms are conjugate iff the crossed homomorphisms are cohomologous. -/
theorem conj_complement_iff (f₁ f₂ : G → N)
    (H₁ H₂ : Subgroup (N ⋊[φ] G)) (hH₁ : ∀ x, x ∈ H₁ ↔ x.left = f₁ x.right)
    (hH₂ : ∀ x, x ∈ H₂ ↔ x.left = f₂ x.right) :
    (∃ x : N ⋊[φ] G, H₂ = H₁.map (MulAut.conj x).toMonoidHom) ↔
      ∃ a : N, ∀ g, f₂ g = a * f₁ g * (φ g a)⁻¹ := by
  -- conjugating by `inl a`
  have L : ∀ (a : N) (y : N ⋊[φ] G), y ∈ H₁.map (MulAut.conj (inl a)).toMonoidHom ↔
      y.left = a * f₁ y.right * (φ y.right a)⁻¹ := by
    intro a y
    rw [Subgroup.mem_map_equiv, hH₁]
    simp only [MulAut.conj_symm_apply, mul_left, mul_right, inv_left, inv_right, left_inl,
      right_inl, inv_one, map_one, MulAut.one_apply, one_mul, mul_one]
    constructor
    · intro h; rw [← h]; group
    · intro h; rw [h]; group
  constructor
  · rintro ⟨x, hx⟩
    -- write `x = inl a * h₀` with `h₀ ∈ H₁`
    set a := x.left * (f₁ x.right)⁻¹
    have h₀ : (⟨f₁ x.right, x.right⟩ : N ⋊[φ] G) ∈ H₁ := (hH₁ _).2 rfl
    have hx' : x = inl a * ⟨f₁ x.right, x.right⟩ := by
      apply SemidirectProduct.ext
      · simp [a]
      · simp
    have hmap : H₁.map (MulAut.conj x).toMonoidHom = H₁.map (MulAut.conj (inl a)).toMonoidHom := by
      ext y
      rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, hx']
      simp only [MulAut.conj_symm_apply, mul_inv_rev]
      rw [show (⟨f₁ x.right, x.right⟩ : N ⋊[φ] G)⁻¹ * (inl a)⁻¹ * y * (inl a * ⟨f₁ x.right, x.right⟩) =
        (⟨f₁ x.right, x.right⟩ : N ⋊[φ] G)⁻¹ * ((inl a)⁻¹ * y * inl a) * ⟨f₁ x.right, x.right⟩ by
          group]
      rw [H₁.mul_mem_cancel_right h₀, H₁.mul_mem_cancel_left (H₁.inv_mem h₀)]
    refine ⟨a, fun g => ?_⟩
    have hy : (⟨f₂ g, g⟩ : N ⋊[φ] G) ∈ H₂ := (hH₂ _).2 rfl
    rw [hx, hmap, L] at hy
    exact hy
  · rintro ⟨a, ha⟩
    refine ⟨inl a, ?_⟩
    ext y
    rw [L, hH₂, ha]

end GroupCohomologyExtra
