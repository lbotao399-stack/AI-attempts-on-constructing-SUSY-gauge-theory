import XuGap.AnnularSums
import XuGap.ProductMargin
import XuGap.ChartUnit
import XuGap.LogMotion

/-!
# Uniform separation on compact intervals of log radius
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {u z : WeylPair} {s a d b : V} {p q : Bool} {T t : ℝ}

theorem exp_distance (hx : x ≠ 0) (ht : t ≤ T) :
    12 * (Real.exp (-T) * ‖(-x) - x‖ / 16) <
      ‖Real.exp (-t) • (-x) - Real.exp (-t) • x‖ := by
  have a := two_sites (show (0:ℝ) < 1 by norm_num) hx
  simp only [one_smul] at a
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm a))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have w := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg ht)) h.le
  linarith [mul_pos (Real.exp_pos (-T)) h]

theorem MultipletChart.annular_pair (hs : SingleParity F p s) (ha : SingleParity F q a)
    (hx : x ≠ 0) : AnnularCuts J
      (fun c t => C.linePair physicalUnit x (-x) s a (Real.exp t) c) := by
  refine ⟨fun c _ => C.line_cont hs ha hx c,fun T _ => ?_⟩
  have e := two_sites (show (0:ℝ) < 1 by norm_num) hx
  simp only [one_smul] at e
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm e))
  have hr : 0 < Real.exp (-T) * ‖(-x) - x‖ / 16 := by positivity
  obtain ⟨m,K,y⟩ := (C.approx hs physicalUnit hr).margin (C.approx ha physicalUnit hr)
    (C.coherent _ _) (C.coherent _ _) hr
  exact ⟨m,K,fun _ ht => y _ _ (exp_distance hx ht.2)⟩

#print axioms XuGap.exp_distance
#print axioms XuGap.MultipletChart.annular_pair

end XuGap
