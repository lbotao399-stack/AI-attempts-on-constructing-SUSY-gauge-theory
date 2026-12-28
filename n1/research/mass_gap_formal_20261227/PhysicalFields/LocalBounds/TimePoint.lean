import LocalBounds.FinalInput

/-!
# A time smear as an actual point form on the original domain

An L¹-normalized test retains exactly the original polynomial energy
order and constant. The physical energy block remains the integral of
the translated block. No orbit in the full operator norm is required.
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)
local notation "OpH" => H →L[ℂ] H

theorem Compose.time_block_int (m : Motion s) (e : ℝ) :
    Integrable (fun t : ℝ => f t • (m.tr e).orbit (A.block e) (t • basis 0)) := by
  have h : Continuous (fun t : ℝ => (m.tr e).orbit (A.block e) (t • basis 0)) :=
    ((m.tr e).differentiable _).continuous.comp (continuous_id.smul continuous_const)
  exact (f.integrable.norm.mul_const ‖A.block e‖).mono'
    (f.continuous.smul h).aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((m.tr e).bound _ _) (norm_nonneg _)))

theorem Compose.time_point_bound (hf : (∫ t, ‖f t‖) = 1) (he : 0 < e)
    (u v : D) (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    ‖⟪u,Temporal.smear g pos A f v⟫_ℂ‖ ≤ A.cost * (1+e)^A.order * ‖u‖ * ‖v‖ := by
  have h := Temporal.cut_form g pos A f e he u v
  rw [show s.cut.core he.le u = u from Subtype.ext hu,
    show s.cut.core he.le v = v from Subtype.ext hv] at h
  let W : OpH := ∫ t, f t • (m.tr e).orbit (A.block e) (t • basis 0)
  have bound : ‖W‖ ≤ A.cost * (1+e)^A.order := by
    have hi : Integrable (fun t => ‖f t‖ * ‖A.block e‖) volume :=
      f.integrable.norm.mul_const _
    refine (norm_integral_le_of_norm_le hi ?_).trans ?_
    · filter_upwards with t
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((m.tr e).bound _ _) (norm_nonneg _)
    · rw [integral_mul_const,hf,one_mul]
      exact A.bound he
  rw [h]
  calc
    ‖⟪(u:H),W v⟫_ℂ‖ ≤ ‖(u:H)‖ * ‖W v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (A.cost * (1+e)^A.order * ‖v‖) :=
      mul_le_mul_of_nonneg_left (W.le_of_opNorm_le bound v) (norm_nonneg _)
    _ = _ := by ring

def Compose.timePoint (hf : (∫ t, ‖f t‖) = 1) : Point s where
  cost := A.cost
  order := A.order
  nonneg := A.nonneg
  form := {
    toFun u := {
      toFun v := ⟪u,Temporal.smear g pos A f v⟫_ℂ
      map_add' v w := by rw [map_add,inner_add_right]
      map_smul' c v := by rw [map_smul,inner_smul_right]; rfl }
    map_add' u v := by ext w; exact inner_add_left _ _ _
    map_smul' c u := by ext v; exact inner_smul_left _ _ _ }
  poly _ he := time_point_bound g pos A f hf he

theorem Compose.time_point_block (hf : (∫ t, ‖f t‖) = 1) (he : 0 < e) :
    (timePoint g pos A f hf).block e =
      ∫ t, f t • (m.tr e).orbit (A.block e) (t • basis 0) := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [Point.matrix _ he]
  exact Temporal.cut_form g pos A f e he u v

theorem Compose.time_point_regular (hf : (∫ t, ‖f t‖) = 1) (u v : D) :
    (timePoint g pos A f hf).regular.form u v = ⟪u,Temporal.smear g pos A f v⟫_ℂ :=
  tendsto_nhds_unique ((timePoint g pos A f hf).partial_limit u v)
    ((s.trunc_limit u).inner (𝕜 := ℂ) (s.time_limit (Temporal.field g pos A) f v))

#print axioms XuGap.Compose.time_block_int
#print axioms XuGap.Compose.time_point_bound
#print axioms XuGap.Compose.time_point_block
#print axioms XuGap.Compose.time_point_regular
end XuGap
