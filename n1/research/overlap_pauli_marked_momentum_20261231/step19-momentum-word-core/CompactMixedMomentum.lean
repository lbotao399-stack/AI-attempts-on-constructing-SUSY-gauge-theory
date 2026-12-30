import CompactWordMomentum
/-! Actual finite mixed products on the single compact plant span.
Every intermediate application is in the corresponding exact unbounded
operator domain; we assert no global unbounded commutation relation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace
open Filter Set
open Step18.Canonical Step19Prep.HeatCore Step19Prep.Actual
open Step19Prep.Spacetime Step19Prep.Generator Paper.CanonicalOS
namespace Step19Prep.WordMomentum
variable {S : Hierarchy} {R : LabelReflection} {u : ℝ}
variable {G : YM.Kernel.Gram (halfGram S actualJointTensor R 3 u)}
variable {h : CorrelationInput 3 u (halfGram S actualJointTensor R 3 u)}
variable (F : TranslationFlow G h.translations)

theorem compact_coordinate_momentum (w : CompactHalfWord 3 u) (μ : Fin 4) :
    ∃ x : (momentum F (coordinate μ)).domain,(x:G.H)=G.plant w.val ∧
      momentum F (coordinate μ) x∈compactPlantSpan (G:=G) := by
  by_cases hm : μ=3
  · subst μ
    rw [momentum_time_eq_generator]
    obtain ⟨x,hx,he⟩ := compact_normal_generator F w
    exact ⟨x,hx,he ▸ compactPlant_mem_span (derivativeCompactWord (coordinate 3) w)⟩
  · let v : transverse 3 := ⟨coordinate μ,by change coordinate μ 3=0; simp [coordinate,Ne.symm hm]⟩
    obtain ⟨x,hx,he⟩ := compact_tangent_momentum F w v
    refine ⟨x,hx,?_⟩
    rw [he]
    exact Submodule.smul_mem _ _ (compactPlant_mem_span (derivativeCompactWord v w))

def compactMomentumStableDomain (d : Paper.Space) : Submodule ℂ G.H :=
  ((compactPlantSpan (G:=G)).comap (momentum F d).toFun).map (momentum F d).domain.subtype

theorem compactSpan_coordinate_stable (μ : Fin 4) :
    compactPlantSpan (G:=G)≤compactMomentumStableDomain F (coordinate μ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  obtain ⟨x,hx,he⟩ := compact_coordinate_momentum F w μ
  exact ⟨x,he,hx⟩

theorem compactSpan_coordinate_domain (μ : Fin 4) :
    compactPlantSpan (G:=G)≤(momentum F (coordinate μ)).domain := by
  intro x hx
  obtain ⟨y,_,hy⟩ := compactSpan_coordinate_stable F μ hx
  rw [←hy]
  exact y.property

theorem compactSpan_coordinate_image (μ : Fin 4) (x : (momentum F (coordinate μ)).domain)
    (hx : (x:G.H)∈compactPlantSpan (G:=G)) :
    momentum F (coordinate μ) x∈compactPlantSpan (G:=G) := by
  obtain ⟨y,hy,he⟩ := compactSpan_coordinate_stable F μ hx
  have hxy : y=x := Subtype.ext he
  change momentum F (coordinate μ) y∈compactPlantSpan (G:=G) at hy
  simpa only [hxy] using hy

theorem compactSpan_common_domain : compactPlantSpan (G:=G)≤commonDomain F := by
  intro x hx
  exact (commonDomain_mem F x).mpr fun μ=>compactSpan_coordinate_domain F μ hx

/-- Exact directional momenta from the already established all-direction
linearity, with no new analytic assumption or unbounded extension. -/
theorem compactSpan_momentum_domain (d : Paper.Space) :
    compactPlantSpan (G:=G)≤(momentum F d).domain := by
  intro x hx
  exact all_directionDomain_mem F ⟨x,compactSpan_common_domain F hx⟩ d

theorem compactSpan_momentum_image (d : Paper.Space) (x : (momentum F d).domain)
    (hx : (x:G.H)∈compactPlantSpan (G:=G)) :
    momentum F d x∈compactPlantSpan (G:=G) := by
  let y : commonDomain F := ⟨x,compactSpan_common_domain F hx⟩
  have he : (⟨(y:G.H),all_directionDomain_mem F y d⟩:(momentum F d).domain)=x := Subtype.ext rfl
  have h := all_momentum_linear F y d
  rw [he] at h
  rw [h]
  apply Submodule.sum_mem
  intro μ _
  exact Submodule.smul_mem _ _ (compactSpan_coordinate_image F μ _ hx)

/-- Exact graph of ordered momentum products, with a domain witness at
each stage. The first list element acts first. -/
def orderedGraph : List Paper.Space→G.H→G.H→Prop
  | [] => fun x y=>y=x
  | d::ds => fun x y=>∃ z : (momentum F d).domain,
      (z:G.H)=x ∧ orderedGraph ds (momentum F d z) y

/-- All finite ordered sequences of directions (including repetitions and
time directions) act on the same compact span, returning to that span. -/
theorem compactSpan_orderedGraph (ds : List Paper.Space) (x : G.H)
    (hx : x∈compactPlantSpan (G:=G)) :
    ∃ y : G.H,y∈compactPlantSpan (G:=G) ∧ orderedGraph F ds x y := by
  induction ds generalizing x with
  | nil => exact ⟨x,hx,rfl⟩
  | cons d ds ih =>
    let z : (momentum F d).domain := ⟨x,compactSpan_momentum_domain F d hx⟩
    obtain ⟨y,hy,he⟩ := ih (momentum F d z) (compactSpan_momentum_image F d z hx)
    exact ⟨y,hy,z,rfl,he⟩

theorem orderedGraph_functional (ds : List Paper.Space) {x y z : G.H}
    (hy : orderedGraph F ds x y) (hz : orderedGraph F ds x z) : y=z := by
  induction ds generalizing x y z with
  | nil => exact hy.trans hz.symm
  | cons d ds ih =>
    obtain ⟨a,ha,hea⟩ := hy
    obtain ⟨b,hb,heb⟩ := hz
    have he : a=b := Subtype.ext (ha.trans hb.symm)
    subst b
    exact ih hea heb

end Step19Prep.WordMomentum
