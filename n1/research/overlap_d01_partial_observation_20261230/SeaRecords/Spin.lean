import SeaRecords.Constant

/-! Exact sign of every chiral atom. It also holds off the supported heights, including the inactive fields. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {m l : MeasurableSpace (Field s × ℝ)}
open ActualU2GaugeMass

variable {σ : ℝ}

include hs in
theorem sign_unit (hc : Chiral s f σ) : ‖-(σ:ℂ)‖ = 1 := by
  have e := (hc _ (stage_active s hs (identity_gauge_positive _).ne')).1
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,e,Real.sqrt_one]

include hs in
theorem signed_atom (hc : Chiral s f σ) (U : Field s) (c : ℝ) :
    -(σ:ℂ) * chargeAt s f (spinFamily s f) U c =
      (‖chargeAt s f (spinFamily s f) U c‖ : ℂ) := by
  by_cases he : chargeAt s f (spinFamily s f) U c = 0
  · simp [he]
  have ha := atom_active hs he
  let d : ℝ := sea s U * (s.mass *
    ‖act (star (center U s.mass)) (act (heightProjection U c) (dual (f U)))‖ ^ 2)
  have hd : 0 ≤ d := mul_nonneg (sea_nonneg s hs _) (mul_nonneg ha.2.1.le (sq_nonneg _))
  have e : -(σ:ℂ) * chargeAt s f (spinFamily s f) U c = (d:ℂ) := by
    rw [charge_formula hs,spinFamily,← mul_assoc,neg_mul_neg,mul_assoc,mul_left_comm,projected_signed ha (hc U ha)]
    exact (Complex.ofReal_mul _ _).symm
  have en := congrArg norm e
  rw [norm_mul,sign_unit hs hc,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hd] at en
  rw [en,e]

include hs in
theorem spin_test (hc : Chiral s f σ) :
    value s f (spinFamily s f) (fun _ => -(σ:ℂ)) =
      (readTV s f (spinFamily s f) : ℂ) := by
  have e : observed s f (spinFamily s f) (fun _ => -(σ:ℂ)) =
      fun U => (densityTV s f (spinFamily s f) U : ℂ) := by
    funext U
    rw [← charge_density hs]
    simp only [observed,SeaSpectator.packet,signed_atom hs hc,Complex.ofReal_sum]
  rw [value,e,integral_complex_ofReal,readTV,Complex.ofReal_div]

include hs in
theorem spin_tv (hc : Chiral s f σ) : readTV s f (spinFamily s f) = budget s f := by
  have e := spin_test hs hc
  rw [value_const hs] at e
  change -(σ:ℂ) * orderedPair s f = _ at e
  rw [read_price hs hc] at e
  exact Complex.ofReal_injective e.symm

include hs in
theorem spin_best (hf : Controlled s f A) (hc : Chiral s f σ) (hm : m ≤ full s) :
    best s f (spinFamily s f) m = budget s f := by
  have hw := spin_control hf
  rw [← spin_tv hs hc]
  apply le_antisymm (best_le hs hf hw hm)
  apply (restricted_optimum hs hf hw hm).2
  refine ⟨fun _ => -(σ:ℂ),measurable_const,fun _ => (sign_unit hs hc).le,?_⟩
  rw [spin_test hs hc,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg ((best_nonneg s f _ m).trans (best_le hs hf hw hm))

include hs in
theorem spin_scatter (hf : Controlled s f A) (hc : Chiral s f σ) (hm : m ≤ full s) :
    scatter s f (spinFamily s f) m = 0 := by
  rw [scatter_zero hs hf (spin_control hf) hm,← no_loss hs hf (spin_control hf) hm,
    spin_best hs hf hc hm,spin_tv hs hc]

#print axioms XuGap.SeaRecords.sign_unit
#print axioms XuGap.SeaRecords.signed_atom
#print axioms XuGap.SeaRecords.spin_test
#print axioms XuGap.SeaRecords.spin_tv
#print axioms XuGap.SeaRecords.spin_best
#print axioms XuGap.SeaRecords.spin_scatter

end XuGap.SeaRecords
