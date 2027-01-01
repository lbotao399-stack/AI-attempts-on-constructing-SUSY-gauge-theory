import ChargeLimit.Bulk.Invariant

/-! Integrate a fresh left multiplier at one link of a product Haar space. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
variable {E I R : Type} [LinearOrder R] {p : E} {f : Links E → ℝ}
  {s : Finset I} {h : I → R} {m : ℝ} {F : I → Links E → ℝ} {a : I → E}

def changeAt (p : E) (g : SU2) (U : Links E) : Links E :=
  fun e => if e = p then g * U e else U e

lemma hit (p : E) (g : SU2) (U : Links E) : changeAt p g U p = g * U p :=
  if_pos rfl

lemma miss {e : E} (he : e ≠ p) (g : SU2) (U : Links E) : changeAt p g U e = U e :=
  if_neg he

lemma change_cont (p : E) :
    Continuous (fun z : Links E × SU2 => changeAt p z.2 z.1) := by
  apply continuous_pi
  intro e
  unfold changeAt
  split_ifs
  · exact continuous_snd.mul ((continuous_apply e).comp continuous_fst)
  exact (continuous_apply e).comp continuous_fst

lemma resample [Fintype E] (p : E) (hf : Continuous f) :
    (∫ U, f U ∂law E) = ∫ U, ∫ g, f (changeAt p g U) ∂haar ∂law E := by
  have hh : Continuous (Function.uncurry (fun U : Links E => fun g => f (changeAt p g U))) :=
    hf.comp (change_cont p)
  have hi := hh.integrable_of_hasCompactSupport (μ:=(law E).prod haar)
    (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hi]
  have he (g : SU2) : changeAt p g = fun U => changeAt p g 1 * U := by
    funext U e
    simp only [changeAt,Pi.mul_apply,Pi.one_apply,mul_one]
    split <;> simp
  have hm (g : SU2) := Haar.left (changeAt p g 1)
  have hx (g : SU2) : (∫ U, f (changeAt p g U) ∂law E) = ∫ U, f U ∂law E := by
    rw [he g]
    conv_rhs =>
      rw [← (hm g).map_eq,integral_map (hm g).measurable.aemeasurable hf.aestronglyMeasurable]
  simp only [hx,integral_const,probReal_univ,one_smul]

end ChargeLimit.Bulk
