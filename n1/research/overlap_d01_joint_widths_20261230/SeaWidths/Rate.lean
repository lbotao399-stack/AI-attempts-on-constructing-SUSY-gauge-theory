import SeaWidths.PathLocal

/-! Restore the spacing for local prices and the per-key sums. Constants can retain their dependence on the cutoff. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {ι κ : Type*} {T : Roster s.reference.geometry.n ι κ} {W : ℝ}
    {B r : ι → ℕ} {P : ι → ℝ}
variable {f w : Family s} {A p E d H : ℝ} {L : ℕ}

def rate (a : ℝ) := a ^ ((4:ℝ)/5)

theorem rate_bounds {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) : a ≤ rate a ∧ rate a ≤ 1 := by
  constructor
  · calc a = a ^ (1:ℝ) := (Real.rpow_one _).symm
         _ ≤ rate a := Real.rpow_le_rpow_of_exponent_ge ha hu (by norm_num)
  · exact Real.rpow_le_one ha.le hu (by norm_num : 0 ≤ (4:ℝ)/5)

theorem separate {a W Q D : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hd : 0 ≤ D) :
    (Real.sqrt (W * (Q * rate a)) + Real.sqrt (D*a))^2 ≤
      (Real.sqrt (W*Q) + Real.sqrt D)^2 * rate a := by
  have hr : 0 ≤ rate a := ha.le.trans (rate_bounds ha hu).1
  calc
    _ ≤ (Real.sqrt (W * (Q * rate a)) + Real.sqrt (D*rate a))^2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (rate_bounds ha hu).1 hd))) _
    _ = _ := by
      rw [← mul_assoc W, Real.sqrt_mul' _ hr,Real.sqrt_mul' D hr,
        ← add_mul,mul_pow,Real.sq_sqrt hr]

include hs in
theorem ordinary (h : Collection s T B r P W) (hl : overlap T L)
    {D Q J : ℝ} (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hf : Controlled s f (J * Real.sqrt s.reference.spacing))
    (hp : budget s f ≤ D * s.reference.spacing)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (he : charge (s:=s) T B r P d (Q * rate s.reference.spacing)) :
    Controlled s (assembled T + f) ((Real.sqrt (L * W) + J) * Real.sqrt s.reference.spacing) ∧
    budget s (assembled T + f) ≤ (Real.sqrt (W*Q) + Real.sqrt D)^2 * rate s.reference.spacing := by
  have ha := s.reference.spacing_pos
  constructor
  · rw [add_mul,← Real.sqrt_mul' _ ha.le]
    exact full_control h hl hf
  · have hn := mul_nonneg hQ (ha.le.trans (rate_bounds ha h₁).1)
    exact (local_price hs h hl hf hp h₁ hd he hn).trans (separate ha h₁ hD)

#print axioms XuGap.SeaWidths.rate
#print axioms XuGap.SeaWidths.rate_bounds
#print axioms XuGap.SeaWidths.separate
#print axioms XuGap.SeaWidths.ordinary

end XuGap.SeaWidths
