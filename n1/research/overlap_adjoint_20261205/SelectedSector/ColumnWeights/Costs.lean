import ColumnWeights.Scalar

/-! Uniform prices for direct, transported and noise rows. The long-path amplitude uses the flat absolute mass. The two local support radii enter only in the exponential envelope. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt)
open WickJets (priced)
open LocalRows (tau tau_nn)
open SourceWeights (Estimates charge pullPrice pullRate transportRate faceSite bondSite)
open AxialCopies (Geometry Squares cell center root)
open PatchGap (Label Plaquette potential Data rows)
open PhysicalWindows (Coordinate parents keep held)
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P B₀ M l m : ℕ} [NeZero l] [NeZero m]
    {t D A B W ρ Z k α β γ : ℝ} {f g : E → ℝ}

variable {H S T J K I : Type} [Fintype H] [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {live fixed : Finset (Link (l*m))}
    {o : ActualNativeFaceSelectorBall851.Site m} {X : E → Data H (l*m) m}
    {i : H} {p : Plaquette (l*m)} {e : Link m} {c : Fin 3} {j : Fin 2}
    (b : Estimates N a live X P B₀ o t W D A B ρ Z k)

def rate (N P : ℕ) (W D : ℝ) := max (transportRate N P W D) (pullRate N P W)

def factor (N P : ℕ) (ρ Z : ℝ) := max Z (charge N P ρ * (3*Z))

def response (N P B₀ : ℕ) (A ρ Z : ℝ) :=
  Z*(factor N P ρ Z * (A*Real.exp (ρ*(B₀+2))))

def affine (N P : ℕ) (B ρ Z k : ℝ) :=
  Z * (factor N P ρ Z * B + pullPrice N P ρ Z k)

theorem factor_nn (hz : 0 ≤ Z) (N P : ℕ) (ρ : ℝ) : 0 ≤ factor N P ρ Z :=
  hz.trans (le_max_left _ _)

include b in
theorem rate_nn : 0 ≤ rate N P W D :=
  (SourceWeights.transportRate_nn b.rate b.velocity _ _).trans (le_max_left _ _)

include b in
theorem direct_le : D*2^P ≤ rate N P W D :=
  (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans (SourceWeights.rotation_one N))
    (SourceWeights.linkRate_nn b.velocity))).trans (le_max_left _ _)

include b in
theorem response_nn : 0 ≤ response N P B₀ A ρ Z :=
  mul_nonneg (zero_le_one.trans b.constant)
    (mul_nonneg (factor_nn (zero_le_one.trans b.constant) _ _ _)
      (mul_nonneg (zero_le_one.trans b.linear) (Real.exp_pos _).le))

include b in
theorem affine_nn : 0 ≤ affine N P B ρ Z k :=
  mul_nonneg (zero_le_one.trans b.constant)
    (add_nonneg (mul_nonneg (factor_nn (zero_le_one.trans b.constant) _ _ _) (zero_le_one.trans b.affine))
      (SourceWeights.pullPrice_nn b.decay (zero_le_one.trans b.constant) _ _ _))

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.rate
#print axioms XuGap.ColumnWeights.factor
#print axioms XuGap.ColumnWeights.response
#print axioms XuGap.ColumnWeights.affine
#print axioms XuGap.ColumnWeights.factor_nn
#print axioms XuGap.ColumnWeights.rate_nn
#print axioms XuGap.ColumnWeights.direct_le
#print axioms XuGap.ColumnWeights.response_nn
#print axioms XuGap.ColumnWeights.affine_nn
