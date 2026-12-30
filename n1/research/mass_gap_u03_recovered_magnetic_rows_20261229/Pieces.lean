import Recovered.Tight

/-! Every local measure has a finite mass. Its integrals use the true microscopic vacuum. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)


def ShellSelection.piece (k : ℕ) : Measure PairBox :=
  ENNReal.ofReal (R k/(1 - (Z.out k).val 1)) • pairMeasure (Z.good k)

theorem ShellSelection.finite (k : ℕ) : IsFiniteMeasure (Z.piece k) := by
  letI := pair_finite (Z.good k)
  exact ⟨by
    unfold ShellSelection.piece
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem ShellSelection.integral (k : ℕ) (h : C(PairBox,ℝ)) :
    (∫ x, h x ∂Z.piece k) = R k/(1 - (Z.out k).val 1) * (Z.out k).val h := by
  have a := div_nonneg (P k).le (sub_nonneg.mpr (Z.good k).2.2)
  rw [ShellSelection.piece,integral_smul_measure,ENNReal.toReal_ofReal a,
    smul_eq_mul,pair_representation]

theorem ShellSelection.exchange (k : ℕ) (h : C(PairBox,ℝ)) :
    (∫ x, h x.swap ∂Z.piece k) = ∫ x, h x ∂Z.piece k := by
  change (∫ x, flipPair h x ∂Z.piece k) = _
  rw [Z.integral,Z.integral,(Z.good k).2.1]

theorem ShellSelection.shell_limit (a : Z.stays) (k : ℕ) (h : C(PairBox,ℝ)) :
    Tendsto (fun u => amount (z₀.stage u) (shell k*h)) inOrder
      (𝓝 (∫ x, h x ∂Z.piece k)) := by
  rw [Z.integral]
  have v := (tendsto_const_nhds (x:=R k)).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (Z.tends k 1)) (sub_pos.mpr (a k)).ne'
  exact (v.mul (Z.tends k h)).congr (fun u => inner_exact _ _ _ _)

theorem ShellSelection.dichotomy : boundedShells z₀ ↔ Z.stays := by
  refine ⟨Z.stays_of_bound,fun a k => ?_⟩
  have e := Z.shell_limit a k 1
  simp only [mul_one] at e
  exact ⟨_,((e.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ u => (le_of_lt u)).frequently⟩

#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.piece
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.finite
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.integral
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.exchange
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.shell_limit
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.dichotomy

end XuGap.MagneticGrid.Recovered
end
