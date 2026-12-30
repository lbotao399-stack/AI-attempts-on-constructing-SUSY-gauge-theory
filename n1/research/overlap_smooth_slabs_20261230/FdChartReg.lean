import FdChartWords
import FdChartOrdinary
import FdChartPhase

/-!
# Read the original word and every normalized box on one compact set
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
open SectorValue ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory}

theorem chart_regular : ChartRegularClaim := by
  classical
  intro T L P R M A h d k w r
  obtain ⟨n,p,f,y,a⟩ := chart_unpack r
  obtain ⟨W,c,s,z⟩ := regular_region a
  obtain ⟨Z,e,t⟩ := k p
  have b : R.admitted (chartList A p f) := y ▸ w.property.1
  let u (g : Fin n → Test) : Word R :=
    if x : Apart g then ⟨chartList A p g,chart_right x (d p f a b g x)⟩ else w
  have eq (g : Fin n → Test) (x : OSInsertion.Ordinary W g) :
      (u g).val = chartList A p g := by
    simp [u,ordinary_apart c z x]
  have raw (v : Word R) (q : (Fin n → E4) → ℂ)
      (l : WordMode W u w (complexTensor f) q v) :
      ∃ g, Apart g ∧ v.val = chartList A p g ∧ q = complexTensor g := by
    rcases l with ⟨rfl,rfl⟩ | ⟨g,x,rfl,rfl⟩
    · exact ⟨f,a,y,rfl⟩
    exact ⟨g,ordinary_apart c z x,eq g x,(tensor_real x).symm⟩
  refine ⟨n,(fun i => A.letter (p i) (f i)),complexTensor f,u,W,Z,y,?_,
    ⟨c,tensor_continuous f,s,e.mono (Set.prod_mono z z),?_⟩,?_⟩
  · intro x hx i
    rw [A.support]
    have m : x ∈ tsupport (complexTensor f) := subset_closure hx
    rw [product_support] at m
    exact m i (mem_univ _)
  · intro v q v' q' l l'
    obtain ⟨g,x,j,rfl⟩ := raw v q l
    obtain ⟨g',x',j',rfl⟩ := raw v' q' l'
    exact t v v' g g' x j x' j'
  intro g x _
  exact ⟨(fun i => A.letter (p i) (g i)),eq g x,
    fun i => ⟨⟨p i,g i,(x.1 i).1,rfl⟩,A.support _ _⟩⟩

#print axioms FieldReconstruction.chart_regular
end FieldReconstruction
