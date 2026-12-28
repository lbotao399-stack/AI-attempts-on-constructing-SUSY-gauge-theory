import ModeTriple

/-!
# Exact exchange of position weights and differences on the dual finite torus
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]

open XuGap.NativeOverlapGradientSymbol947

def radialTerm (v : FlatGrid n) : FlatGrid n :=
  asSite.symm (fun x => (freqEnergy x:ℂ) • v x)

theorem radial_value (v : FlatGrid n) (x : FlatSite n) :
    radialTerm v x = (freqEnergy x:ℂ) • v x := rfl

theorem centered_phase (k x : FlatSite n) :
    star (character k x)*(freqEnergy x:ℂ) =
      ∑ i : Fin 4, ((star (character k x) - star (character (k+coordinateStep i) x)) +
      (star (character k x) - star (character (k-coordinateStep i) x))) := by
  have h : freqEnergy x = ∑ i : Fin 4, ‖ZMod.stdAddChar (x i)-1‖^2 := by
    simp only [centered_forward_symbol,freqEnergy,wilsonT,mul_sum]
  rw [h,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have e := congrArg star (center_chord k x i)
  have a (r : ℝ) : star (r:ℂ) = (r:ℂ) := Complex.conj_ofReal _
  rw [star_add,star_sub,star_sub,star_mul,star_pow,a,mul_comm] at e
  rw [Complex.ofReal_pow,e]

theorem radial_mode (v : FlatGrid n) (k : FlatSite n) :
    mode k (radialTerm v) =
      ∑ i : Fin 4, (mode k v - mode (k+coordinateStep i) v +
        (mode k v - mode (k-coordinateStep i) v)) := by
  change (∑ x, star (character k x) • ((freqEnergy x:ℂ) • v x)) =
    ∑ i : Fin 4, ((∑ x, star (character k x) • v x) -
      (∑ x, star (character (k+coordinateStep i) x) • v x) +
      ((∑ x, star (character k x) • v x) - (∑ x, star (character (k-coordinateStep i) x) • v x)))
  simp_rw [smul_smul,centered_phase,sum_smul,add_smul,sub_smul]
  rw [sum_comm]
  simp only [sum_add_distrib,sum_sub_distrib]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.radial_value
#print axioms XuGap.MagneticGrid.centered_phase
#print axioms XuGap.MagneticGrid.radial_mode
