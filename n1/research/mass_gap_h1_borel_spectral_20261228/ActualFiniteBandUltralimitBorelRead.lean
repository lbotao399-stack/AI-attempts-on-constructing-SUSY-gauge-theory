import XuGap.ActualFiniteBandUltralimitBorelLinear
import XuGap.ActualFiniteBandUltralimitBorelSquare

/-! The actual bounded Borel read as a continuous linear operator,
constructed from vector limits. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
open CompactlySupported CompactlySupportedContinuousMap MeasureTheory

def actualBorelLinearMap (f : FourMomentum → ℂ) (hf : BoundedSymbol f) :
    Hilbert U S e he →ₗ[ℂ] Hilbert U S e he where
  toFun x := actualBorelVector U S e he x f hf
  map_add' x y := actualBorelVector_add U S e he x y f hf
  map_smul' c x := actualBorelVector_smul U S e he c x f hf

def actualBorelRead (f : FourMomentum → ℂ) (hf : BoundedSymbol f) :
    Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  (actualBorelLinearMap U S e he f hf).mkContinuous (Classical.choose hf.2)
    (fun x => actualBorelVector_bound U S e he x f hf _ (Classical.choose_spec hf.2))

theorem actualBorelRead_apply (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (x : Hilbert U S e he) : actualBorelRead U S e he f hf x = actualBorelVector U S e he x f hf := rfl

theorem actualBorelRead_cost (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (K : ℝ) (hk : ∀ p, ‖f p‖ ≤ K) : ‖actualBorelRead U S e he f hf‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (f 0)).trans (hk 0))
  intro x
  exact actualBorelVector_bound U S e he x f hf K hk

theorem actualBorelRead_square (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (x : Hilbert U S e he) :
    ‖actualBorelRead U S e he f hf x‖^2 = ∫ p, ‖f p‖^2 ∂actualLimitMeasure U S e he x :=
  actualBorelVector_square U S e he x f hf

theorem actualBorelRead_compact (g : C_c(FourMomentum,ℂ)) :
    actualBorelRead U S e he (ccCplxSymbol g) (ccCplxSymbol_bounded g) = ccCplxRead U S e he g := by
  apply ContinuousLinearMap.ext
  intro x
  have h := actualBorelVector_unique U S e he x (ccCplxSymbol g) (ccCplxSymbol_bounded g)
    (fun _ => g) (by simp [ccCplxSymbol])
  exact tendsto_nhds_unique h tendsto_const_nhds

def actualFullRead (f : FourMomentum → ℂ) : Hilbert U S e he →L[ℂ] Hilbert U S e he := by
  classical
  exact if hf : BoundedSymbol f then actualBorelRead U S e he f hf else 0

theorem actualFullRead_bounded (f : FourMomentum → ℂ) (hf : BoundedSymbol f) :
    actualFullRead U S e he f = actualBorelRead U S e he f hf := by
  unfold actualFullRead
  rw [dif_pos hf]


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_apply
#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_cost
#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_square
#print axioms XuGap.ActualUltraPreHilbert.actualBorelRead_compact
#print axioms XuGap.ActualUltraPreHilbert.actualFullRead_bounded
end XuGap
