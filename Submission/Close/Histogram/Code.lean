import Submission.Close.Histogram.Center

/-! Turn a profile into the entire set of its bit realizations.
The type restriction acts on the physical coordinates, before any
address map. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Histogram
open Close.Physical Close.Physical.Nine Close.Space Finset
open Face.LogBounds Shape
namespace Part

variable {T I : Type} [Fintype I] (e : Part) (L : Nine.Plan T I) (t : T)

def realize (u : I → Finset Plane) : Bits I Plane := fun j => decide (j.2 ∈ u j.1)

theorem realize_injective : Function.Injective (realize (I := I)) := by
  intro x y h
  funext i
  ext p
  have e := congrFun h (i,p)
  simpa only [realize,decide_eq_decide] using e

def options (y : Profile I) :=
  Fintype.piFinset (fun i => powersetCard (y i).val (e.mask (L t i)))

def codes (y : Profile I) := (e.options L t y).image realize

theorem codes_size (y : Profile I) :
    (e.codes L t y).card = ∏ i, (e.size (kind L t i)).choose (y i).val := by
  rw [codes,card_image_of_injective _ realize_injective,options,Fintype.card_piFinset]
  simp only [card_powersetCard,mask_size,kind]

theorem population_realize (u : I → Finset Plane) (i : I) :
    population (realize u) i = (u i).card := by
  simp only [population,realize,decide_eq_true_eq,filter_mem_eq_inter,univ_inter]

theorem decodes {y : Profile I} {x : Bits I Plane} (h : x ∈ e.codes L t y) :
    profile x = y ∧ e.restrict L t x = x := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  have v := fun i => mem_powersetCard.mp (Fintype.mem_piFinset.mp hu i)
  constructor
  · funext i
    exact Fin.ext ((population_realize u i).trans (v i).2)
  · funext j
    by_cases he : j.2 ∈ e.mask (L t j.1)
    · simp [restrict,select,he,realize]
    · have hw : j.2 ∉ u j.1 := fun hm => he ((v j.1).1 hm)
      simp [restrict,select,he,realize,hw]

/- Keep the concrete biUnion behind a proved equality. Otherwise reduction of
   dependent membership unfolds every finite table in the coverage proof. -/
private opaque sealPool {α : Type} (x : α) : {y : α // y = x} := ⟨x, rfl⟩

def pool := (sealPool ((e.profiles L t).biUnion (e.codes L t))).val

theorem pool_eq : e.pool L t = (e.profiles L t).biUnion (e.codes L t) :=
  (sealPool _).property

theorem good {x : Bits I Plane} (h : x ∈ e.pool L t) :
    e.Matches L t (profile x) ∧ e.restrict L t x = x ∧ x ∈ e.codes L t (profile x) := by
  rw [pool_eq] at h
  obtain ⟨y,hy,hx⟩ := mem_biUnion.mp h
  obtain ⟨rfl,hz⟩ := e.decodes L t hx
  exact ⟨(mem_filter.mp hy).2,hz,hx⟩

theorem pool_card : (e.pool L t).card = ∑ y ∈ e.profiles L t, (e.codes L t y).card := by
  rw [pool_eq]
  apply card_biUnion
  intro y _ z _ h
  exact disjoint_left.mpr fun _ a b => h
    ((e.decodes L t a).1.symm.trans (e.decodes L t b).1)

theorem fiber_subset (x : Bits I Plane) :
    (e.pool L t).filter (fun u => profile u = profile x) ⊆ e.codes L t (profile x) := by
  intro u hu
  obtain ⟨a,h⟩ := mem_filter.mp hu
  rw [← h]
  exact (e.good L t a).2.2

end Part
end Close.Histogram
