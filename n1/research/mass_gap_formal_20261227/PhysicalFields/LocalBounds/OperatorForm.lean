import LocalBounds.WeightedDomain

/-!
# A real Banach space of test parameters for unbounded point forms

A bounded operator T is sent to the time smear of
  (u,v) ↦ ⟪W u,T W v⟫.
This makes sense for all T. Even though W is generally unbounded, the
smear preserves the full smooth domain and has a core adjoint.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest) (n : ℕ)
local notation "OpH" => H →L[ℂ] H

def Compose.weightedForm (s : Sector D) (n : ℕ) (T : OpH) : Point s where
  cost := ‖T‖
  nonneg := norm_nonneg _
  order := (n+1)+(n+1)
  form := {
    toFun u := {
      toFun v := ⟪energyWeight s n u,T (energyWeight s n v)⟫_ℂ
      map_add' v w := by rw [map_add,map_add,inner_add_right]
      map_smul' c v := by rw [map_smul,map_smul,inner_smul_right]; rfl }
    map_add' u v := by ext w; simp [map_add,inner_add_left]
    map_smul' c u := by ext v; simp [map_smul,inner_smul_left] }
  poly e he u v hu hv := by
    calc
      ‖⟪energyWeight s n u,T (energyWeight s n v)⟫_ℂ‖ ≤
          ‖energyWeight s n u‖ * ‖T (energyWeight s n v)‖ := norm_inner_le_norm _ _
      _ ≤ ((1+e)^(n+1) * ‖u‖) * (‖T‖ * ((1+e)^(n+1) * ‖v‖)) :=
        mul_le_mul (weight_cut n he hu)
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (weight_cut n he hv) (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring

theorem Compose.weighted_regular (s : Sector D) (T : OpH) (u v : D) :
    (weightedForm s n T).regular.form u v =
      ⟪energyWeight s n u,T (energyWeight s n v)⟫_ℂ :=
  tendsto_nhds_unique ((weightedForm s n T).partial_limit u v)
    ((weight_limit n s u).inner (𝕜:=ℂ) ((T.continuous.tendsto _).comp (weight_limit n s v)))

theorem Compose.weighted_inner (T : OpH) (u v : D) :
    ⟪u,(lineOperator g pos (weightedForm s n T) f 0).act v⟫_ℂ =
      ∫ t, f t * ⟪m.U (t • basis 0) (energyWeight s n u),
        T (m.U (t • basis 0) (energyWeight s n v))⟫_ℂ := by
  change ⟪u,(Chart.line 0).smear g pos (weightedForm s n T) f v⟫_ℂ = _
  rw [Chart.weak]
  apply integral_congr_ae
  filter_upwards with t
  rw [weighted_regular,weight_move,weight_move]
  simp only [Chart.line,zero_add]

theorem Compose.weighted_int (T : OpH) (u v : D) :
    Integrable (fun t => f t * ⟪m.U (t • basis 0) (energyWeight s n u),
        T (m.U (t • basis 0) (energyWeight s n v))⟫_ℂ) := by
  have hi := Chart.weak_integrable (Chart.line 0) m (weightedForm s n T) f u v
  simpa only [weighted_regular,weight_move,Chart.line,zero_add] using hi

def Compose.weightedMap (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (f : TimeTest) (n : ℕ) : (OpH) →ₗ[ℂ] Ops D where
  toFun T := lineOperator g pos (weightedForm s n T) f 0
  map_add' T U := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    change ⟪u,(lineOperator g pos (weightedForm s n (T+U)) f 0).act v⟫_ℂ =
      ⟪u,(lineOperator g pos (weightedForm s n T) f 0).act v +
        (lineOperator g pos (weightedForm s n U) f 0).act v⟫_ℂ
    rw [inner_add_right,weighted_inner,weighted_inner,weighted_inner]
    simp_rw [ContinuousLinearMap.add_apply,inner_add_right,mul_add]
    exact integral_add (weighted_int (m:=m) f n T u v) (weighted_int (m:=m) f n U u v)
  map_smul' c T := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    change ⟪u,(lineOperator g pos (weightedForm s n (c • T)) f 0).act v⟫_ℂ =
      ⟪u,c • (lineOperator g pos (weightedForm s n T) f 0).act v⟫_ℂ
    rw [inner_smul_right,weighted_inner,weighted_inner,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,mul_left_comm]

theorem Compose.weighted_weak :
    weakFamily ((weightedMap g pos f n).restrictScalars ℝ) := by
  intro u v
  let L : (OpH) →ₗ[ℂ] ℂ := {
    toFun T := ⟪u,(weightedMap g pos f n T).act v⟫_ℂ
    map_add' T U := by rw [map_add]; exact inner_add_right _ _ _
    map_smul' c T := by rw [map_smul]; exact inner_smul_right _ _ _ }
  let C := ‖energyWeight s n u‖ * ‖energyWeight s n v‖
  have h (T : OpH) : ‖L T‖ ≤ ((∫ t, ‖f t‖) * C) * ‖T‖ := by
    change ‖⟪u,(lineOperator g pos (weightedForm s n T) f 0).act v⟫_ℂ‖ ≤ _
    rw [weighted_inner]
    have hi : Integrable (fun t => ‖f t‖ * (C * ‖T‖)) := f.integrable.norm.mul_const _
    refine (norm_integral_le_of_norm_le hi ?_).trans ?_
    · filter_upwards with t
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      refine (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans ?_
      rw [m.unit_norm,m.unit_norm]
      unfold C
      exact le_of_eq (by ring)
    · rw [integral_mul_const,← mul_assoc]
  exact (L.mkContinuous _ h).continuous

#print axioms XuGap.Compose.weighted_regular
#print axioms XuGap.Compose.weighted_inner
#print axioms XuGap.Compose.weighted_int
#print axioms XuGap.Compose.weighted_weak
end XuGap
