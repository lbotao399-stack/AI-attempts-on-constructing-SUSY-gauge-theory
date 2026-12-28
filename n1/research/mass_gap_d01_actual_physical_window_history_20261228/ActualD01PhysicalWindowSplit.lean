import XuGap.ActualD01IntegratedVariation
import XuGap.ActualD01PositiveFilterTrace
namespace XuGap.ActualD01PhysicalWindowSplit
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection
open ActualD01OriginalTwoSource ActualD01SingularOpposite ActualD01PositiveFilterTrace
open ActualU1PolaritySpectralU01
open XuGap.OriginalMeasure
variable {n:ℕ} [NeZero n]
/-- The cut is on the actual fine overlap energy, not on a retained matrix. -/
def highProjection (U:Config n) (q:ℝ):Op n :=
  energyMask U (fun x=>decide (q^2<x))
theorem regular_low_high_add (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hD:IsUnit (overlap U)) (q:ℝ):
    lowProjection U q+highProjection U q=1 := by
  unfold lowProjection highProjection energyMask
  rw [←spec_add,←spec_one _ (energyFrame_unitary_right U)]
  apply congrArg (spec (energyFrame U))
  funext i
  have hi:=energy_eigen_positive β U h hD i
  by_cases hs:energyEigen U i≤q^2
  · simp [hi,hs,not_lt.mpr hs]
  · simp [hi,hs,lt_of_not_ge hs]
theorem low_plus_chir (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (q:ℝ) (f:Slot n→ℂ) (hf:f ᵥ* chir=f):
    (f ᵥ* lowProjection U q) ᵥ* chir=f ᵥ* lowProjection U q := by
  have hc:=energyMask_commutes U (fun x=>decide (0<x∧x≤q^2)) chir (energy_chir_commutes β U h)
  change Commute (lowProjection U q) chir at hc
  rw [Matrix.vecMul_vecMul,hc.eq,←Matrix.vecMul_vecMul,hf]
theorem high_plus_chir (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (q:ℝ) (f:Slot n→ℂ) (hf:f ᵥ* chir=f):
    (f ᵥ* highProjection U q) ᵥ* chir=f ᵥ* highProjection U q := by
  have hc:=energyMask_commutes U (fun x=>decide (q^2<x)) chir (energy_chir_commutes β U h)
  change Commute (highProjection U q) chir at hc
  rw [Matrix.vecMul_vecMul,hc.eq,←Matrix.vecMul_vecMul,hf]
variable (r:ActualU1FiniteRegulator)
/-- No vacuum quotient on any field. Singular opposite rows vanish separately. -/
theorem original_opposite_window_split (U:r.gaugeConfig) (h:gaugeDensity r.beta U≠0)
    (q:ℝ) (f g:r.slots→ℂ) (hf:f ᵥ* chir=f) (hg:g ᵥ* chir= -g):
    fieldWord U masslessTuning 2 ![f,g]=
      fieldWord U masslessTuning 2 ![f ᵥ* lowProjection U q,g]+
      fieldWord U masslessTuning 2 ![f ᵥ* highProjection U q,g] := by
  by_cases hD:IsUnit (overlap U)
  · rw [opposite_original_two_word r.beta U h hD f g hf hg,
      opposite_original_two_word r.beta U h hD _ g (low_plus_chir r.beta U h q f hf) hg,
      opposite_original_two_word r.beta U h hD _ g (high_plus_chir r.beta U h q f hf) hg]
    rw [←add_mul,←dotProduct_add,←Matrix.vecMul_add,regular_low_high_add r.beta U h hD q,Matrix.vecMul_one]
  · have hunit:¬IsUnit (r.actualD U):=by simpa [fixed_massless_literal] using hD
    rw [singular_opposite_original_word_zero r U h hunit f g hf hg,
      singular_opposite_original_word_zero r U h hunit _ g (low_plus_chir r.beta U h q f hf) hg,
      singular_opposite_original_word_zero r U h hunit _ g (high_plus_chir r.beta U h q f hf) hg,add_zero]
#print axioms regular_low_high_add
#print axioms low_plus_chir
#print axioms high_plus_chir
#print axioms original_opposite_window_split
end
end XuGap.ActualD01PhysicalWindowSplit
