import SeaTranslations.Direction

/-! Reversing the measured axis takes the integrated forward trace to its complex conjugate. The two minus signs come from gamma and chiral symmetry. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

theorem mirror_back {n : ℕ} [NeZero n] (U : Config n) (i : Fin 4) :
    (mirror i).actOp (forward U i) = -star (forward (mirrored i U) i) := by
  rw [forward,map_mul,mirror_spin,spin_parallel,mirror_parallel,forward,
    star_mul,liftSpin_star,gamma_star,neg_mul]
  exact congrArg Neg.neg ((actualWilsonFrame (mirrored i U)).spin_star i i).eq

include hs
theorem trace_real (i : Fin 4) :
    conj (traceRead s (fun U => forward U i)) = traceRead s (fun U => forward U i) := by
  have a := trace_exchange hs (reflection i) (fun U => forward U i)
    (fun U => -star (forward U i)) (fun U => mirror_back U i)
  have hz : conj s.Z = s.Z := by
    apply Complex.ext <;> simp [stage_real]
  refine Eq.trans ?_ a
  rw [traceRead,traceRead,map_div₀,hz,← integral_conj]
  apply congrArg (· / s.Z)
  apply integral_congr_ae
  filter_upwards with U
  by_cases h : sea s U = 0
  · simp [h]
  rw [map_mul,Complex.conj_ofReal,neg_mul,Matrix.trace_neg,
    trace_back (sea_active s hs h),neg_neg,Complex.star_def]

theorem singlet_real (x : Site s.reference.geometry.n) (i l : Fin 4) :
    (singlet s x i l).im = 0 := by
  have p : (Fintype.card (Slot s.reference.geometry.n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have e := trace_real hs i
  rw [trace_singlet hs x i l,map_mul,map_natCast,map_neg] at e
  have q := congrArg Complex.im (neg_injective (mul_left_cancel₀ p e))
  rw [Complex.conj_im] at q
  linarith

#print axioms XuGap.SeaTranslations.mirror_back
#print axioms XuGap.SeaTranslations.trace_real
#print axioms XuGap.SeaTranslations.singlet_real

end XuGap.SeaTranslations
