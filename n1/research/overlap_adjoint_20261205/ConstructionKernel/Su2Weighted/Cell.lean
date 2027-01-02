import Su2Weighted.Slope
import Su2Block.Entries

/-! Four actual internal legs bound the change of the exponent from the cell root. The estimate uses the full physical factor 1/9. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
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

def coarse (f : Site (n*3) → ℝ) (x : Site n) := f (cells n (x,0))

variable [NeZero n] {f : Site (n*3) → ℝ} {t : ℝ}

theorem segment_slope (h₀ : 0 ≤ t) (hf : Slope t f) (x : Site n) (μ : Fin 4)
    (v : Fin 3 → Site 3) (hv : segment μ v) (i : Fin 3) :
    |f (cells n (x,v 0)) - f (cells n (x,v i))| ≤ 2*t := by
  have h := hf (cells n (x,v 0)) μ
  have h' := hf (cells n (x,v 1)) μ
  rw [(leg_step x hv 0 1 rfl).1] at h
  rw [(leg_step x hv 1 2 rfl).1] at h'
  fin_cases i
  · simp; linarith
  · change |f (cells n (x,v 0)) - f (cells n (x,v 1))| ≤ _
    linarith
  exact (abs_sub_le _ _ _).trans ((add_le_add h h').trans_eq (by ring))

theorem root_slope (h₀ : 0 ≤ t) (hf : Slope t f) (x : Site n) (u : Site 3) :
    |coarse f x - f (cells n (x,u))| ≤ 8*t := by
  have h₀' : segment 0 (fun i => (i,0,0,0)) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j ν h
    fin_cases ν <;> first | rfl | exact (h rfl).elim
  have h₁ : segment 1 (fun i => (u.1,i,0,0)) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j ν h
    fin_cases ν <;> first | rfl | exact (h rfl).elim
  have h₂ : segment 2 (fun i => (u.1,u.2.1,i,0)) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j ν h
    fin_cases ν <;> first | rfl | exact (h rfl).elim
  have h₃ : segment 3 (fun i => (u.1,u.2.1,u.2.2.1,i)) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j ν h
    fin_cases ν <;> first | rfl | exact (h rfl).elim
  have hc (a b c : ℝ) {r s : ℝ} (h : |a-b| ≤ r) (k : |b-c| ≤ s) :
      |a-c| ≤ r+s := (abs_sub_le _ _ _).trans (add_le_add h k)
  exact (hc _ _ _ (hc _ _ _ (hc _ _ _ (segment_slope h₀ hf x _ _ h₀' u.1)
    (segment_slope h₀ hf x _ _ h₁ u.2.1)) (segment_slope h₀ hf x _ _ h₂ u.2.2.1))
    (segment_slope h₀ hf x _ _ h₃ u.2.2.2)).trans_eq (by ring)

theorem unit_average (U : Config (n*3)) : ‖average U‖ = 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (average U)ᴴ
  rw [Matrix.conjTranspose_conjTranspose,average_orthogonal,norm_one,
    Matrix.l2_opNorm_conjTranspose] at he
  nlinarith [norm_nonneg (average U)]

theorem back_change (U : Config (n*3)) (h₀ : 0 ≤ t) (h₁ : t ≤ 1/8) (hf : Slope t f) :
    ‖weight (slots f) (slots (coarse f)) (average U)ᴴ - (average U)ᴴ‖ ≤ 16*t := by
  have he := one_row (slots f) (slots (coarse f)) (average U)ᴴ home (by
    intro i j hij
    by_cases hj : j.1 = ((cells n).symm i.1).1
    · exact congrArg (coarse f) hj
    exact (hij (by simp [Matrix.conjTranspose_apply,average_entry,hj])).elim)
    (t:=8*t) (by positivity) (by linarith) (by
      intro i
      rw [abs_sub_comm]
      change |coarse f ((cells n).symm i.1).1 - f i.1| ≤ _
      simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using
        root_slope h₀ hf ((cells n).symm i.1).1 ((cells n).symm i.1).2)
  rw [Matrix.l2_opNorm_conjTranspose,unit_average] at he
  linarith

theorem front_change (U : Config (n*3)) (h₀ : 0 ≤ t) (h₁ : t ≤ 1/8) (hf : Slope t f) :
    ‖weight (slots (coarse f)) (slots f) (average U) - average U‖ ≤ 16*t := by
  have he := back_change U h₀ h₁ hf.neg
  rw [dagger,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose,slots_neg,
    show coarse (-f) = -coarse f from rfl,slots_neg,neg_neg,neg_neg] at he
  exact he

end XuGap.Su2Construction.Weighted
end
