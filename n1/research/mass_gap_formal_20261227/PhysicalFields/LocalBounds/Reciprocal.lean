import LocalBounds.TransferExtension
import LocalBounds.RootKernel

/-!
The normalized division along a probe's own ray is performed before
dilation. Both odd variations will use this same compact profile.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

variable {L : Finset Chart} {v : ℂ}


theorem Compose.probe_coordinate (p : Probe L) (k : Momentum) (hk : k ∈ tsupport p.test.f) :
    rayCoordinate p.spinor k ≠ 0 := by
  obtain ⟨δ,hδ,h⟩ := p.normalized.2.2
  have hp := h k hk
  intro hz
  rw [← ray_coordinate,hz,Complex.ofReal_zero,norm_zero] at hp
  exact (not_le.mpr hδ) hp

theorem Compose.rescaled_support (f : CompactTransfer) (e ρ : ℝ) {k : Momentum}
    (hk : k ∈ tsupport (atScale f e ρ).f) : (ratio e ρ)⁻¹ • k ∈ tsupport f.f := by
  let a := fun z : Momentum => (ratio e ρ)⁻¹ • z
  have hc : Continuous a := continuous_const.smul continuous_id
  have hs : Function.support (atScale f e ρ).f ⊆ a ⁻¹' tsupport f.f :=
    fun _ h => subset_closure (s := Function.support f.f) h
  exact closure_minimal hs ((isClosed_tsupport _).preimage hc) hk

theorem Compose.inverse_support (hv : v ≠ 0) (p : Probe L) (ρ e : ℝ)
    (k : Momentum) (hk : k ∈ tsupport (inverseAt hv p ρ e).f) : rayCoordinate p.spinor k ≠ 0 := by
  have hs := (undo_spec hv p.unit.le (atScale p.test e ρ)).support hk
  have hm : k ∈ tsupport (atScale p.test e ρ).f :=
    tsupport_mul_subset_left (g := fun k : Momentum => multiplier ((2:ℝ) • k)) hs
  have nz := probe_coordinate p _ (rescaled_support p.test e ρ hm)
  intro hz
  apply nz
  rw [map_smul,hz,smul_zero]

def Compose.reciprocalProfile (p : Probe L) : CompactTransfer where
  f k := p.test.f k * (rayCoordinate p.spinor k : ℂ)⁻¹
  smooth := patch_reciprocal p.test.smooth (rayCoordinate p.spinor) (probe_coordinate p)
  compact := p.test.compact.mul_right

def Compose.innerTest (hv : v ≠ 0) (p : Probe L) (ρ e : ℝ) : CompactTransfer :=
  undo hv p.w (atScale (reciprocalProfile p) e ρ)

theorem Compose.inner_cost (hv : v ≠ 0) (p : Probe L) (ρ e : ℝ) :
    kernelNorm (innerTest hv p ρ e) ≤
      kernelNorm (reciprocalProfile p) * kernelNorm (rootMultiplier hv p.w) :=
  undo_cost hv p.unit.le _ e ρ

theorem Compose.inner_formula (hv : v ≠ 0) (p : Probe L) {ρ e : ℝ} (hρ : 0 < ρ)
    (he : 0 < e) (k : Momentum) :
    (innerTest hv p ρ e).f k = ((e*ρ : ℝ) : ℂ) *
      ((inverseAt hv p ρ e).f k * (rayCoordinate p.spinor k : ℂ)⁻¹) := by
  rw [innerTest,inverseAt,undo_product hv p.unit.le,undo_product hv p.unit.le]
  simp only [atScale,dilate,reciprocalProfile,map_smul,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_inv,mul_inv_rev,inv_inv,ratio_eq he hρ]
  ring

#print axioms XuGap.Compose.probe_coordinate
#print axioms XuGap.Compose.rescaled_support
#print axioms XuGap.Compose.inverse_support
#print axioms XuGap.Compose.inner_cost
#print axioms XuGap.Compose.inner_formula
end XuGap
