import XuGap.PeriodicComparison
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Eventual equality on the complement of the diagonal in a chart
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {l : Filter ι} {k : ι → V × V → ℂ}

def offDiagonal (V : Type*) : Set (V × V) := {z | z.1 ≠ z.2}

theorem offDiagonal_connected (h : 1 < Module.rank ℝ V) :
    IsConnected (offDiagonal V) := by
  let D : V × V →ₗ[ℝ] V := LinearMap.fst ℝ V V - LinearMap.snd ℝ V V
  have d : Function.Surjective D := fun v => ⟨(v,0),sub_zero v⟩
  have e : offDiagonal V = ((LinearMap.ker D : Set (V × V)))ᶜ := by
    ext z
    simp [offDiagonal,LinearMap.mem_ker,D,sub_eq_zero]
  rw [e]
  apply isConnected_compl_of_one_lt_codim
  rw [(D.quotKerEquivOfSurjective d).rank_eq]
  exact h

theorem chart_four : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace,Fintype.card_fin]
  norm_num

/-- Coordinates fill Euclidean space after using an open chart.
Any shrinking convolution may be used. The neighborhood is fixed
first. The onset for its derivative statement can depend on it. -/
def FlatAway (l : Filter ι) (k : ι → V × V → ℂ) : Prop :=
  ∀ z ∈ offDiagonal V, ∃ U : Set (V × V), IsOpen U ∧ Convex ℝ U ∧ z ∈ U ∧
    ∀ᶠ i in l, ∀ w ∈ U, HasFDerivAt (k i) (0 : V × V →L[ℝ] ℂ) w

theorem FlatAway.near (f : FlatAway l k) {z : V × V} (a : z ∈ offDiagonal V) :
    ∃ U ∈ 𝓝 z, ∀ᶠ i in l, ∀ w ∈ U, k i w = k i z := by
  obtain ⟨U,o,c,u,h⟩ := f z a
  refine ⟨U,o.mem_nhds u,?_⟩
  filter_upwards [h] with i g
  intro w hw
  exact c.is_const_of_fderivWithin_eq_zero
    (fun y hy => (g y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [fderivWithin_of_isOpen o hy,(g y hy).fderiv]) hw u

theorem FlatAway.pair (f : FlatAway l k) (h : 1 < Module.rank ℝ V)
    {x y : V × V} (a : x ∈ offDiagonal V) (b : y ∈ offDiagonal V) :
    ∀ᶠ i in l, k i x = k i y := by
  letI := isPreconnected_iff_preconnectedSpace.mp (offDiagonal_connected h).isPreconnected
  let g : offDiagonal V → Germ l ℂ := fun z => Germ.ofFun (fun i => k i z.val)
  have q : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro z
    obtain ⟨U,u,e⟩ := f.near z.property
    have v := (continuous_subtype_val.tendsto z).eventually (eventually_mem_set.mpr u)
    filter_upwards [v] with w hw
    exact Germ.coe_eq.mpr (e.mono fun i hi => hi w hw)
  exact Germ.coe_eq.mp (q.apply_eq_of_preconnectedSpace ⟨x,a⟩ ⟨y,b⟩)


#print axioms XuGap.offDiagonal_connected
#print axioms XuGap.chart_four
#print axioms XuGap.FlatAway.near
#print axioms XuGap.FlatAway.pair

end XuGap
