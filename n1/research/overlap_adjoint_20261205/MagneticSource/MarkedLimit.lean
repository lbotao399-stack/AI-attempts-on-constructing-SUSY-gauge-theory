import PairedLimit
import PositivePatch

/-!
# The original two-source units and the compensated reading at fixed terminal side
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {K : ℕ} {U : Config S.n} {B D : ℝ} {s : Selection}
variable {d : Band U B} {m : ℕ} {Z : Reading d m}
variable {L : List Stencil} {z : Increments S.n} {b e : ℝ}

def compensated (S : MagneticScales) (w : ℝ) {U : Config S.n} {d : Band U B} (Z : Reading d m)
    (l : List (Fields S.n)) (z : Increments S.n) (j : ℕ) : ℝ :=
  Real.exp w * (S.a^4 * S.h⁻¹^2)^2 * (wordRead Z l (z.source j)).re

theorem original_weight (S : MagneticScales) :
    (S.a^4 * S.h⁻¹^2)^2 = S.weight := by unfold MagneticScales.weight; ring

def Represents (S : MagneticScales) (w : ℝ) {U : Config S.n} {d : Band U B} (Z : Reading d m) (z : Increments S.n)
    (b : ℝ) : Prop :=
  ∀ u ∈ missing d.F, ∀ v ∈ missing d.F,
    ‖u‖ = 1 → ‖v‖ = 1 → ⟪v,u⟫_ℂ = 0 → ⟪v,gridJ physicalJ u⟫_ℂ = 0 →
    Tendsto (compensated S w Z (fourColumns u v) z) atTop (𝓝 b)

theorem full_expansion (t : Terminal S K) (p : 0 ≤ D)
    (h : loops (seam U) (D*(S.n:ℝ)⁻¹^2))
    (q : U ∈ patch (center t) ((S.n:ℝ)⁻¹^4))
    {d : Band U t.B} {Z : Reading d m} (o : Ordered Z)
    (k : normalizedTest L) (c : NormalTerms d D t.s L (gridProbe S.n 0 K)
      (gridProbe S.n Real.pi K) z e)
    (small : e ≤ 1/2) (short : stencilPrice L*shiftPrice D t.B*(S.n:ℝ)⁻¹ ≤ 1)
    (good : fullBudget d D t.s L e ≤ 1/64)
    (w : ℝ) (bound : -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ w) (a : Represents S w Z z b) :
    Nonempty (Expansion S K t.B U b) := by
  refine ⟨⟨d,m,Z,o,w,bound,?_⟩⟩
  intro u hu v hv nu nv av bv
  obtain ⟨y,hy,lim⟩ := paired_limit p h t.timed q o k
    (probe_unit S.n 0 K) (probe_unit S.n Real.pi K) c small short good hu hv nu nv
  refine ⟨y,hy,?_⟩
  rw [← original_weight]
  exact tendsto_nhds_unique (a u hu v hv nu nv av bv)
    (tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp lim))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.original_weight
#print axioms XuGap.MagneticGrid.full_expansion
