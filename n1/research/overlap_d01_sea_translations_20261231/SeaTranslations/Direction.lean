import SeaTranslations.Trace
import SeaTranslations.SwapWilson
import SeaTranslations.SpinEquality

/-! A partial trace over a prescribed direction is a nonzero scalar multiple of every singlet with that direction. Therefore no choice of axis is necessary. -/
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

include hs

theorem trace_singlet (x : Site s.reference.geometry.n) (i l : Fin 4) :
    traceRead s (fun U => forward U i) =
      (Fintype.card (Slot s.reference.geometry.n) : ℂ) * (-singlet s x i l) := by
  rw [trace_sum hs]
  have e (j : Slot s.reference.geometry.n) :
      diagRead s (fun U => forward U i) j = -singlet s x i l := by
    rcases j with ⟨y,k,a⟩
    rw [read_singlet hs,singlet_at_site hs y x,singlet_spin hs x i k,singlet_spin hs x i l]
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem trace_axis (i j : Fin 4) :
    traceRead s (fun U => forward U i) = traceRead s (fun U => forward U j) := by
  by_cases h : i = j
  · rw [h]
  have q := trace_exchange hs (exchangeAxes h) (fun U => forward U (Equiv.swap i j i))
    (fun U => forward U i) (fun U => swap_forward h U i)
  rwa [Equiv.swap_apply_left] at q

theorem singlet_eq (x y : Site s.reference.geometry.n) (i j l k : Fin 4) :
    singlet s x i l = singlet s y j k := by
  have z : (Fintype.card (Slot s.reference.geometry.n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have e := trace_axis hs i j
  rw [trace_singlet hs x i l,trace_singlet hs y j k] at e
  exact neg_injective (mul_left_cancel₀ z e)

theorem prescribed (x : Site s.reference.geometry.n) (i l : Fin 4) :
    rate s.reference.geometry.n / 8 ≤ -(singlet s x i l).re := by
  obtain ⟨y,j,k,h⟩ := fix_link hs
  rw [singlet_eq hs x y i j l k]
  exact h

#print axioms XuGap.SeaTranslations.trace_singlet
#print axioms XuGap.SeaTranslations.trace_axis
#print axioms XuGap.SeaTranslations.singlet_eq
#print axioms XuGap.SeaTranslations.prescribed

end XuGap.SeaTranslations
