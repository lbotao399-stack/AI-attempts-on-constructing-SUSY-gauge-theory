import ChargeLimit.Bulk.Height
import ChargeLimit.Bulk.Average
import ChargeLimit.GibbsUpper

/-! The same one-link Gaussian controls the volume of an orbit segment and the pure Wilson integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

lemma kernel_cont (s : ℝ) : Continuous (Gibbs.kernel s) :=
  (continuous_const.mul (Gibbs.continuous_chord.pow 2)).rexp

lemma moved (s : ℝ) (z : SU2) :
    (∫ g, Gibbs.kernel s (g*z) ∂haar) = Gibbs.gaussian s := by
  conv_rhs =>
    rw [Gibbs.gaussian,← (Haar.right_one z).map_eq,integral_map
      (Haar.right_one z).measurable.aemeasurable (kernel_cont s).aestronglyMeasurable]

lemma gaussian_bound :
    ∃ d C : ℝ, 0 < d ∧ 1 ≤ C ∧ ∀ β r : ℝ, 0 < β → 0 < r → β*r^2 = 1 → r ≤ d →
      Gibbs.gaussian (β/2) ≤ C*r^3 := by
  obtain ⟨v,hv,h⟩ := Gibbs.upper (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨d,_,k,hd,_,_,hk⟩ := Gibbs.Volume.cubic_mass
  refine ⟨d,max 1 (v*k),hd,le_max_left _ _,fun β r hb hr ht hu => ?_⟩
  rw [show β/2 = 1/2*β by ring]
  refine (h β r hb hr ht).trans ?_
  have he := mul_le_mul_of_nonneg_left (hk r hr hu).2 (zero_le_one.trans hv)
  rw [← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

lemma vertex_count (N : ℕ+) : (vertices N).card + 1 = count N := by
  rw [vertices,Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ,
    TreeHaar.card_sites,count]

end ChargeLimit.Bulk
