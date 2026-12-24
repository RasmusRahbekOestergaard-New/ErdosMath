import Mathlib

/-!
# Schanuel's lemma and the horseshoe lemma

* `HomologicalAlgebraExtra.schanuel`: if `0 → K → P → M → 0` and `0 → K' → P' → M → 0` are short
  exact with `P`, `P'` projective, then `K ⊕ P' ≅ K' ⊕ P`.
* `HomologicalAlgebraExtra.horseshoe`: the inductive step of the horseshoe lemma. Given a short
  exact sequence `0 → A → B → C → 0` and surjections `P_A ↠ A`, `P_C ↠ C` with `P_C` projective,
  there is a surjection `P_A ⊕ P_C ↠ B` making both squares commute, and the kernels again form a
  short exact sequence.
-/

namespace HomologicalAlgebraExtra

open LinearMap

variable {R : Type*} [Ring R]

section Schanuel

variable {K P M K' P' : Type*}
  [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
  [AddCommGroup K'] [Module R K'] [AddCommGroup P'] [Module R P']

/-- The pullback `P ×_M P'` as a submodule of `P × P'`. -/
private abbrev pb (p : P →ₗ[R] M) (p' : P' →ₗ[R] M) : Submodule R (P × P') :=
  ker (p ∘ₗ fst R P P' - p' ∘ₗ snd R P P')

/-- If `p' : P' → M` is surjective with kernel `K'` and `P` is projective, the pullback of `p`
and `p'` is `K' × P`. -/
private lemma pb_equiv (i' : K' →ₗ[R] P') (p : P →ₗ[R] M) (p' : P' →ₗ[R] M)
    (hi' : Function.Injective i') (he' : Function.Exact i' p') (hp' : Function.Surjective p')
    [Module.Projective R P] : Nonempty (pb p p' ≃ₗ[R] K' × P) := by
  let q : pb p p' →ₗ[R] P := fst R P P' ∘ₗ (pb p p').subtype
  have hmem : ∀ k : K', ((0 : P), i' k) ∈ pb p p' := fun k => by
    simp [he'.apply_apply_eq_zero]
  let j : K' →ₗ[R] pb p p' := codRestrict (pb p p') (inr R P P' ∘ₗ i') hmem
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨y, hy⟩ := hp' (p x)
    exact ⟨⟨(x, y), by simp [hy]⟩, rfl⟩
  have hj : Function.Injective j := by
    intro a b hab
    apply hi'
    exact congrArg (fun z : pb p p' => (z : P × P').2) hab
  have hex : Function.Exact j q := by
    intro z
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have hz' : p x = p' y := by simpa [sub_eq_zero] using hz
    constructor
    · intro h0
      have hx : x = 0 := h0
      subst hx
      obtain ⟨k, hk⟩ := (he' y).mp (by simpa using hz'.symm)
      exact ⟨k, Subtype.ext (show ((0 : P), i' k) = (0, y) by rw [hk])⟩
    · rintro ⟨k, hk⟩
      exact (congrArg (fun z : pb p p' => (z : P × P').1) hk).symm
  obtain ⟨l, hl⟩ := Module.projective_lifting_property q LinearMap.id hq
  exact ⟨(hex.splitSurjectiveEquiv hj ⟨l, hl⟩).1⟩

/-- **Schanuel's lemma.** If `0 → K → P → M → 0` and `0 → K' → P' → M → 0` are short exact
sequences of `R`-modules with `P` and `P'` projective, then `K ⊕ P' ≅ K' ⊕ P`. -/
theorem schanuel (i : K →ₗ[R] P) (p : P →ₗ[R] M) (i' : K' →ₗ[R] P') (p' : P' →ₗ[R] M)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (hi' : Function.Injective i') (he' : Function.Exact i' p') (hp' : Function.Surjective p')
    [Module.Projective R P] [Module.Projective R P'] :
    Nonempty ((K × P') ≃ₗ[R] (K' × P)) := by
  obtain ⟨e₁⟩ := pb_equiv i' p p' hi' he' hp'
  obtain ⟨e₂⟩ := pb_equiv i p' p hi he hp
  -- the swap `P × P' ≃ P' × P` identifies the two pullbacks
  have hsw : ∀ (p₁ : P →ₗ[R] M) (p₂ : P' →ₗ[R] M) (z : pb p₁ p₂),
      (LinearEquiv.prodComm R P P') (z : P × P') ∈ pb p₂ p₁ := by
    intro p₁ p₂ z
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have : p₁ x = p₂ y := by simpa [sub_eq_zero] using hz
    simp [this]
  have hsw' : ∀ (p₁ : P →ₗ[R] M) (p₂ : P' →ₗ[R] M) (z : pb p₂ p₁),
      (LinearEquiv.prodComm R P' P) (z : P' × P) ∈ pb p₁ p₂ := by
    intro p₁ p₂ z
    obtain ⟨⟨x, y⟩, hz⟩ := z
    have : p₂ x = p₁ y := by simpa [sub_eq_zero] using hz
    simp [this]
  let s : pb p p' ≃ₗ[R] pb p' p := LinearEquiv.ofLinearMap
    (codRestrict _ ((LinearEquiv.prodComm R P P').toLinearMap ∘ₗ (pb p p').subtype)
      (hsw p p'))
    (codRestrict _ ((LinearEquiv.prodComm R P' P).toLinearMap ∘ₗ (pb p' p).subtype)
      (hsw' p p'))
    (by ext ⟨⟨x, y⟩, hz⟩ <;> rfl) (by ext ⟨⟨x, y⟩, hz⟩ <;> rfl)
  exact ⟨e₂.symm.trans (s.symm.trans e₁)⟩

end Schanuel

section Horseshoe

variable {A B C PA PC : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup PA] [Module R PA] [AddCommGroup PC] [Module R PC]

/-- **The horseshoe lemma** (inductive step). Let `0 → A → B → C → 0` be short exact and let
`πA : PA ↠ A`, `πC : PC ↠ C` be surjections with `PC` projective. Then there is a surjection
`π : PA × PC ↠ B` with `π ∘ inl = f ∘ πA` and `g ∘ π = πC ∘ snd`, and the kernels form a short
exact sequence `0 → ker πA → ker π → ker πC → 0` (via `inl` and `snd`). Iterating this builds a
projective resolution of `B` from resolutions of `A` and `C`. -/
theorem horseshoe (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (πA : PA →ₗ[R] A) (πC : PC →ₗ[R] C) (hA : Function.Surjective πA)
    (hC : Function.Surjective πC) [Module.Projective R PC] :
    ∃ π : PA × PC →ₗ[R] B, Function.Surjective π ∧
      π ∘ₗ inl R PA PC = f ∘ₗ πA ∧ g ∘ₗ π = πC ∘ₗ snd R PA PC ∧
      (∀ a, π (a, 0) = 0 → πA a = 0) ∧
      (∀ c, πC c = 0 → ∃ a, π (a, c) = 0) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g πC hg
  have hs' : ∀ c, g (s c) = πC c := fun c => LinearMap.congr_fun hs c
  refine ⟨f ∘ₗ πA ∘ₗ fst R PA PC + s ∘ₗ snd R PA PC, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨c, hc⟩ := hC (g b)
    obtain ⟨a₀, ha₀⟩ := (hfg (b - s c)).mp (by simp [hs', hc])
    obtain ⟨a, rfl⟩ := hA a₀
    exact ⟨(a, c), by simp [ha₀]⟩
  · apply LinearMap.ext; intro a; simp
  · apply LinearMap.ext; rintro ⟨a, c⟩; simp [hs', hfg.apply_apply_eq_zero]
  · intro a h
    apply hf
    simpa using h
  · intro c hc
    obtain ⟨a₀, ha₀⟩ := (hfg (s c)).mp (by simp [hs', hc])
    obtain ⟨a, rfl⟩ := hA a₀
    exact ⟨-a, by simp [ha₀]⟩

end Horseshoe

end HomologicalAlgebraExtra
