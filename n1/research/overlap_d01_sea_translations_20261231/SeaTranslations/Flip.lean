import SeaTranslations.Law

/-! Reflect through the midpoint of a link. The affine offset avoids a separate fermion correction at the seam. -/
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
variable {n : ℕ} [NeZero n]
open ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01

def reverseSite (μ : Fin 4) (x : Site n) : Site n :=
  (if μ = 0 then -x.1-1 else x.1,
   if μ = 1 then -x.2.1-1 else x.2.1,
   if μ = 2 then -x.2.2.1-1 else x.2.2.1,
   if μ = 3 then -x.2.2.2-1 else x.2.2.2)

theorem reverse_twice (μ : Fin 4) (x : Site n) : reverseSite μ (reverseSite μ x) = x := by
  fin_cases μ <;> simp [reverseSite,neg_sub]

def reversePerm (μ : Fin 4) : Equiv.Perm (Site n) :=
  ⟨reverseSite μ,reverseSite μ,reverse_twice μ,reverse_twice μ⟩

theorem reverse_along (μ : Fin 4) (x : Site n) :
    reverseSite μ (advance x μ) = retreat (reverseSite μ x) μ := by
  fin_cases μ <;> simp [ActualFiniteSU2OverlapU01.advance,ActualMicroscopicRowsU01.retreat,reverseSite,neg_add_rev,sub_eq_add_neg,add_comm]

theorem reverse_cross {μ ν : Fin 4} (h : ν ≠ μ) (x : Site n) :
    reverseSite μ (advance x ν) = advance (reverseSite μ x) ν := by
  fin_cases μ <;> fin_cases ν <;> first | rfl | exact (h rfl).elim

def flipEnd (μ : Fin 4) (x : Site n) : Site n := reverseSite μ (advance x μ)

theorem flip_edge (μ : Fin 4) (x : Site n) : advance (flipEnd μ x) μ = reverseSite μ x := by
  rw [flipEnd,reverse_along,advance_retreat]

theorem flip_cross {μ ν : Fin 4} (h : ν ≠ μ) (x : Site n) :
    flipEnd μ (advance x ν) = advance (flipEnd μ x) ν := by
  rw [flipEnd,advance_comm x ν μ,reverse_cross h]
  rfl

#print axioms XuGap.SeaTranslations.reverseSite
#print axioms XuGap.SeaTranslations.reverse_twice
#print axioms XuGap.SeaTranslations.reversePerm
#print axioms XuGap.SeaTranslations.reverse_along
#print axioms XuGap.SeaTranslations.reverse_cross
#print axioms XuGap.SeaTranslations.flipEnd
#print axioms XuGap.SeaTranslations.flip_edge
#print axioms XuGap.SeaTranslations.flip_cross

end XuGap.SeaTranslations
