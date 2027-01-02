import Su2Fine.Square

/-! Slide the varied edge through one later coordinate segment, with zero, one or two adjacent face comparisons. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {β : ℝ} {U : Config (n*3)}

def defect (U : Config (n*3)) (x : Site n) (μ : Fin 4) (u : Site 3) (P R : SU2) :=
  ‖adMatrix (P * U (cells n (x,u),μ)) - adMatrix R‖

theorem slide (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (x : Site n)
    {μ ν : Fin 4} (hμν : μ < ν) {v : Fin 3 → Site 3} (hv : segment ν v)
    (hu : coord (v 0) μ ≠ 2) (i k : Fin 3) (hi : i.val+1 = k.val)
    (P R : SU2) {d : ℝ} (hp : defect U x μ (v i) P R ≤ d) :
    defect U x μ (v k) (P * U (cells n (x,v i),ν))
      (R * U (cells n (x,advance (v i) μ),ν)) ≤ d + 1/60 := by
  have hu' : coord (v i) μ ≠ 2 := by rw [hv.2 i 0 μ hμν.ne.symm]; exact hu
  have hq := next_face h (cells n (x,v i)) hμν P R hp
  rw [(leg_step x hv i k hi).1,(inside x _ _ hu').1] at hq
  exact hq

theorem strip (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (x : Site n)
    {μ ν : Fin 4} (hμν : μ < ν) (v : Fin 3 → Site 3) (hv : segment ν v)
    (hu : coord (v 0) μ ≠ 2) (j : Fin 3)
    {P R : SU2} {d : ℝ} (hp : defect U x μ (v 0) P R ≤ d) :
    defect U x μ (v j) (P * leg U x ν v j)
      (R * leg U x ν (fun i => advance (v i) μ) j) ≤ d + 2/60 := by
  have h₁ := slide h x hμν hv hu 0 1 rfl P R hp
  have h₂ := slide h x hμν hv hu 1 2 rfl _ _ h₁
  fin_cases j
  · change defect U x μ (v 0) (P*1) (R*1) ≤ _
    rw [mul_one,mul_one]
    linarith
  · exact h₁.trans (by linarith)
  · rw [mul_assoc P,mul_assoc R] at h₂
    exact h₂.trans (by linarith)

omit [NeZero n] in
theorem on_leg (U : Config (n*3)) (x : Site n) (μ : Fin 4) (v : Fin 3 → Site 3)
    (P : SU2) (j : Fin 3) (hj : j ≠ 2) :
    defect U x μ (v j) (P * leg U x μ v j) (P * leg U x μ v (j+1)) ≤ 0 := by
  have h : leg U x μ v j * U (cells n (x,v j),μ) = leg U x μ v (j+1) := by
    fin_cases j
    · exact one_mul _
    · rfl
    exact (hj rfl).elim
  rw [defect,mul_assoc,h,sub_self,norm_zero]

end XuGap.Su2Construction.Fine
end
