import ChartSum

/-!
# Integrate every piece before dividing by the common vacuum
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

def localDensity (b : Micro S) (f g : MagCoord → ℝ) (U : Config b.side) :=
  twistedGauge b.β U * pieceRead U b.mass f g

def localRatio (b : Micro S) (f g : MagCoord → ℝ) :=
  (∫ U, localDensity b f g U ∂linkMeasure b.side) / b.vac.integral

variable (b : Micro S) (a : Cover ρ) (K : ℕ)

theorem density_local (hx : x ∈ a.centers) (hy : y ∈ a.centers) :
    Integrable (localDensity b (a.localProbe K 0 x) (a.localProbe K π y)) (linkMeasure b.side) :=
  density_integrable (b.piece _ _ (local_range a K 0 hx) (local_range a K π hy))

theorem ratio_sign (hx : x ∈ a.centers) (hy : y ∈ a.centers) :
    0 ≤ localRatio b (a.localProbe K 0 x) (a.localProbe K π y) :=
  div_nonneg (integral_nonneg (density_nonneg (b.piece _ _ (local_range a K 0 hx)
    (local_range a K π hy)))) (integral_nonneg (density_nonneg b.vac))

theorem density_decomposition (U : Config b.side) :
    (b.pair K).density U = ∑ x ∈ a.centers, ∑ y ∈ a.centers,
      localDensity b (a.localProbe K 0 x) (a.localProbe K π y) U := by
  change twistedGauge b.β U * doubleRead K b.mass U = _
  rw [pair_decomposition U b.mass a K]
  simp only [localDensity,mul_sum]

theorem ratio_decomposition :
    b.quotient K = ∑ x ∈ a.centers, ∑ y ∈ a.centers,
      localRatio b (a.localProbe K 0 x) (a.localProbe K π y) := by
  unfold Micro.quotient Column.integral localRatio
  simp_rw [density_decomposition b a K]
  rw [integral_finset_sum a.centers (fun x hx =>
    integrable_finset_sum _ fun y hy => density_local b a K hx hy),sum_div]
  apply sum_congr rfl
  intro x hx
  rw [integral_finset_sum a.centers (fun y hy => density_local b a K hx hy),sum_div]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.density_local
#print axioms XuGap.MagneticGrid.ratio_sign
#print axioms XuGap.MagneticGrid.density_decomposition
#print axioms XuGap.MagneticGrid.ratio_decomposition
