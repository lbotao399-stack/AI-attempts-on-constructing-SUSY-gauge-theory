import ResidualLaw.SeaEndpoints

/-! Absolute comparison for the normalized original field words
before link integration, including coincident ordered rows. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

local notation "μ" => linkMeasure r.geometry.n
variable {k : ℕ} (x y : Fin k → SourceRow r)

def sea_word_price (t : ℝ) (X D : Fin k → ℝ) :=
  ((sea_wicks (List.ofFn (id : Fin k → Fin k))).map fun e => sea_price
    (fun ij => D ij.1 * X ij.2 + D ij.2 * X ij.1)
    (fun ij => X ij.1 * X ij.2 / t) e.2).sum

include hm hm1 in
theorem sea_uncut_price (X D : Fin k → ℝ)
    (hx : ∀ i, SeaRowsBound r (x i) (X i)) (hy : ∀ i, SeaRowsBound r (y i) (X i))
    (hd : ∀ i, SeaRowError r m (x i-y i) (D i)) :
    SeaCost r m (fun U => ‖sea_expansion r (sea_edges r m true x) (List.ofFn id) U -
      sea_expansion r (sea_edges r m true y) (List.ofFn id) U‖) (sea_word_price m X D) := by
  have e := sea_all_ends r hm hm1 x y (fun _ _ _ => true)
    (fun _ _ _ (_ : Unit) => 1) (List.ofFn id) X D hx hy hd
    (fun _ _ _ => measurable_const) (fun _ _ _ _ => measurable_const)
    (W:=1) zero_le_one (fun _ _ _ _ _ => by simp)
  simpa only [Fintype.sum_unique,show (default : Unit) = () by rfl,sea_cells_uncut,one_mul,sea_word_price,
    sea_marked_edges,sea_edges] using e

include hm hm1 in
theorem sea_density_distance (U : r.gaugeConfig) :
    ‖sea_density r m U (fun i => x i U) - sea_density r m U (fun i => y i U)‖ =
      sea_weight r m U * ‖sea_expansion r (sea_edges r m true x) (List.ofFn id) U -
        sea_expansion r (sea_edges r m true y) (List.ofFn id) U‖ := by
  have e := congrArg₂ (fun a b : ℂ => a-b)
    (sea_physical_expansion r hm hm1 U x) (sea_physical_expansion r hm hm1 U y)
  dsimp only at e
  rw [← mul_sub,← mul_sub] at e
  simpa only [norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sea_weight_nonnegative r hm hm1 U)]
    using congrArg norm e

include hm hm1 in
theorem sea_physical_price (X D : Fin k → ℝ)
    (hx : ∀ i, SeaRowsBound r (x i) (X i)) (hy : ∀ i, SeaRowsBound r (y i) (X i))
    (hd : ∀ i, SeaRowError r m (x i-y i) (D i)) :
    Integrable (fun U =>
      ‖sea_density r m U (fun i => x i U) - sea_density r m U (fun i => y i U)‖) μ ∧
    (∫ U, ‖sea_density r m U (fun i => x i U) - sea_density r m U (fun i => y i U)‖ ∂μ) ≤
      sea_word_price m X D := by
  have e := sea_uncut_price r hm hm1 x y X D hx hy hd
  simp_rw [sea_density_distance r hm hm1 x y]
  exact ⟨e.finite,e.le⟩

#print axioms XuGap.sea_word_price
#print axioms XuGap.sea_uncut_price
#print axioms XuGap.sea_density_distance
#print axioms XuGap.sea_physical_price
end XuGap
