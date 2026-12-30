import SelectedSector.EnergyColumns
import XuGap.ActualCommonRNSpectralCutApprox
import XuGap.DampLift

/-! Restrict the continuous weight to a compact set *after*
identifying the positive-energy window. The raw sharp projection is
supplied by the bands, with its literal closed upper endpoint. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open scoped CompactlySupported
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem}

theorem damp_continuous (m : ℕ) : Continuous (dampSymbol m) := by
  unfold dampSymbol
  exact Complex.continuous_ofReal.comp
    (Continuous.inv₀ (f:=fun p : FourMomentum => (1 + max p.1 0) ^ m)
      (by fun_prop) (by intro p; positivity))

omit [CompleteSpace H] in
theorem cut_damping (S : JointSpectrum H) (m n : ℕ) :
    S.damp m * S.cut (1+(n:ℝ)) =
    S.read (actualContinuousCompact (dampSymbol m) (damp_continuous m) (n+1)) *
      S.cut (1+(n:ℝ)) := by
  let f := actualContinuousCompact (dampSymbol m) (damp_continuous m) (n+1)
  rw [JointSpectrum.damp,JointSpectrum.cut,← S.mul (dampSymbol_bounded _) (energySymbol_bounded _),
    ← S.mul (actualCompactComplex_bounded f) (energySymbol_bounded _)]
  apply S.congr ((dampSymbol_bounded _).product (energySymbol_bounded _))
    ((actualCompactComplex_bounded f).product (energySymbol_bounded _))
  intro p hp
  by_cases hc : p.1 ≤ 1+(n:ℝ)
  · have hn : ‖p‖ ≤ ((n+1:ℕ):ℝ) := by
      rw [Prod.norm_def,Real.norm_of_nonneg ((norm_nonneg _).trans hp),max_eq_left hp]
      push_cast
      linarith
    have hu : actualCompactUnit (n+1) p = 1 := by
      change max 0 (min 1 (((n+1:ℕ):ℝ)+1-‖p‖)) = 1
      rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
    change _ = ((actualCompactUnit (n+1) p:ℂ) * dampSymbol m p) * _
    rw [hu,Complex.ofReal_one,one_mul]
  · simp only [energySymbol,if_neg hc,mul_zero]

theorem OperatorRead.lower {a : H →L[ℂ] H} {b : K →L[ℂ] K}
    (g : OperatorRead C a b) (m n : ℕ)
    (p : OperatorRead C (S.cut (1+(n:ℝ))) (C.spectrum.cut (1+(n:ℝ))))
    (ha : compressed (S.cut (1+(n:ℝ))) a = a)
    (hb : compressed (C.spectrum.cut (1+(n:ℝ))) b = b) :
    OperatorRead C (S.lower m a) (C.spectrum.lower m b) := by
  have h : OperatorRead C (S.damp m * S.cut (1+(n:ℝ)))
      (C.spectrum.damp m * C.spectrum.cut (1+(n:ℝ))) := by
    rw [cut_damping,cut_damping]
    exact (OperatorRead.compact C _).mul p
  have t := (h.mul g).mul h
  have eq {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
      (J : JointSpectrum Y) (x : Y →L[ℂ] Y)
      (hx : compressed (J.cut (1+(n:ℝ))) x = x) :
      J.damp m * J.cut (1+(n:ℝ)) * x * (J.damp m * J.cut (1+(n:ℝ))) = J.lower m x := by
    calc
      _ = J.damp m * compressed (J.cut (1+(n:ℝ))) x * J.damp m := by
        nth_rw 2 [(J.damp_cut m _).eq]
        simp only [compressed,mul_assoc]
      _ = _ := by rw [hx,JointSpectrum.lower_eq]
  rw [eq S a ha,eq C.spectrum b hb] at t
  exact t

#print axioms XuGap.SelectedSector.damp_continuous
#print axioms XuGap.SelectedSector.cut_damping
#print axioms XuGap.SelectedSector.OperatorRead.lower
end XuGap.SelectedSector
