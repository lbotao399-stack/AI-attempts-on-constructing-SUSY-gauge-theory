import SectorRunning.Kernel

/-! A sufficient short-distance estimate using only one rate, for free crossed contractions. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}
variable {P : Programme} {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

def gapError (h : ℕ) : ℝ := (1 / ((h:ℝ)+1))^6

theorem gapError_zero : Tendsto gapError atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : 6 ≠ 0)] using
    (tendsto_one_div_add_atTop_nhds_zero_nat.pow 6)

def WickLimit (Y : Family M) (S : Schwinger) : Prop :=
  ∃ (b : Averages Y) (v : Index → ℕ → ℕ → ℝ),
    (∀ j k h, Tendsto (fun n => (Y.probe j k h n).values S) atTop
      (𝓝 (b.smooth j k,v j k h))) ∧
    ∀ j k, ∃ C : ℝ, ∀ h, |v j k h - ‖b.smooth j k‖^2| ≤ C * gapError h

theorem WickLimit.smooth {Y : Family M} {S : Schwinger} (h : WickLimit Y S) :
    Smooth Y S := by
  obtain ⟨b,v,hu,hv⟩ := h
  intro j
  refine ⟨fun k h => (b.smooth j k,v j k h),fun k => (b.smooth j k,‖b.smooth j k‖^2),
    hu j,fun k => ?_,(b.limit j).prodMk_nhds ((b.limit j).norm.pow 2)⟩
  obtain ⟨C,hC⟩ := hv j k
  refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
  have hc := gapError_zero.const_mul C
  rw [mul_zero] at hc
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact hC n) hc

#print axioms SectorRunning.gapError
#print axioms SectorRunning.gapError_zero
#print axioms SectorRunning.WickLimit
#print axioms SectorRunning.WickLimit.smooth

end SectorRunning
end
