import SelectedSector.TimeWeights
import XuGap.CyclicGraph

/-! Apply the very same finite coefficients to translations of the
chosen vector. The bounded pointwise limit gives strong convergence,
including the vacuum and all atoms at the edge of a window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {m : ℕ} {e : ℝ}

theorem finite_modes (n : ℕ) (f : FourMomentum → ℂ) (hf : f ∈ timeSums n) :
    Modes f := by
  induction hf using Submodule.span_induction with
  | mem _ hx => obtain ⟨k,rfl⟩ := hx; exact Modes.wave _
  | zero => exact Modes.const 0
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact (Modes.const c).mul a

theorem timeSymbol.mem (n : ℕ) (a : ℤ →₀ ℂ) : timeSymbol n a ∈ timeSums n := by
  unfold timeSums
  rw [← Finsupp.range_linearCombination]
  exact ⟨a,rfl⟩

theorem timeSymbol.bounded (n : ℕ) (a : ℤ →₀ ℂ) : BoundedSymbol (timeSymbol n a) :=
  (finite_modes n _ (timeSymbol.mem n a)).bounded

theorem read_time (S : JointSpectrum H) (n : ℕ) (a : ℤ →₀ ℂ) :
    S.read (timeSymbol n a) = ∑ k ∈ a.support, a k • S.U (meshTime n k) := by
  have h (s : Finset ℤ) :
      S.read (∑ k ∈ s, a k • translationWave (meshTime n k)) =
      ∑ k ∈ s, a k • S.U (meshTime n k) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact S.zero
    | insert k s hk ih =>
      rw [Finset.sum_insert hk,Finset.sum_insert hk]
      have h₁ := ((Modes.const (a k)).mul (Modes.wave (meshTime n k))).bounded
      have h₂ := (finite_modes n _ ((timeSums n).sum_mem
        (fun i (_:i ∈ s) => (timeSums n).smul_mem (a i) (mesh_mem n i)))).bounded
      exact (S.read_addition h₁ h₂).trans
        (congrArg₂ (· + ·) (S.scale (a k) (translationWave_bounded _)) ih)
  exact h _

def TimeWeights.vector (d : TimeWeights m e) (S : JointSpectrum H) (n : ℕ) (x : H) : H :=
  ∑ k ∈ (d.a n).support, (d.a n k) • S.U (meshTime n k) x

theorem TimeWeights.strong (d : TimeWeights m e) (S : JointSpectrum H) (x : H) :
    Tendsto (fun n => d.vector S n x) atTop (𝓝 (S.cut e (S.damp m x))) := by
  have h := S.strong (fun n => timeSymbol n (d.a n)) (fun p => energySymbol e p * dampSymbol m p)
    (fun n => timeSymbol.bounded n _) ((energySymbol_bounded _).product (dampSymbol_bounded _))
    (K:=5) (fun n p => ?_) d.limit x
  · rw [S.mul (energySymbol_bounded _) (dampSymbol_bounded _)] at h
    apply h.congr'
    filter_upwards with n
    rw [read_time,ContinuousLinearMap.sum_apply]
    rfl
  · refine (norm_sub_le _ _).trans ?_
    have he : ‖energySymbol e p * dampSymbol m p‖ ≤ 1 := by
      unfold energySymbol
      split
      · rw [one_mul]; exact dampSymbol_unit _ _
      · simp
    linarith [d.bound n p]

#print axioms XuGap.SelectedSector.finite_modes
#print axioms XuGap.SelectedSector.timeSymbol.mem
#print axioms XuGap.SelectedSector.timeSymbol.bounded
#print axioms XuGap.SelectedSector.read_time
#print axioms XuGap.SelectedSector.TimeWeights.vector
#print axioms XuGap.SelectedSector.TimeWeights.strong
end XuGap.SelectedSector
