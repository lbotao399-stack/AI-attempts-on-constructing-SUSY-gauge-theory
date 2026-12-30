import Regularity.Connection

/-!
# A uniform zero-order bound on compact sets for the magnetic equation
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


def reaction (ε : ℝ) (a x : Vec) (w : Fiber) :=
  radial a x (∑ i, G i (potential ε i x w))

theorem reaction_cont (ε : ℝ) (a : Vec) :
    Continuous (fun z : Vec × Fiber => reaction ε a z.1 z.2) := by
  have t : Continuous (fun x => radial a x) :=
    continuous_finset_sum _ (fun i _ => (coord_smooth a i).continuous.smul continuous_const)
  have d : Continuous (fun z : Vec × Fiber => ∑ i, G i (potential ε i z.1 z.2)) :=
    continuous_finset_sum _ fun i _ => (gammaReal i).continuous.comp (potential_cont ε i)
  exact (t.comp continuous_fst).clm_apply d

theorem reaction_smul (ε : ℝ) (a x : Vec) (r : ℝ) (v : Fiber) :
    reaction ε a x (r • v) = r • reaction ε a x v := by
  unfold reaction
  rw [←map_smul,smul_sum]
  simp only [potential_smul,spin_smul]

theorem homogeneous_bound {B : Type*} [TopologicalSpace B] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (F : B → E → E)
    (p : ∀ x (r : ℝ) w, F x (r • w) = r • F x w)
    (g : Continuous (fun z : B × E => F z.1 z.2))
    {K : Set B} (h : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ w, ‖F x w‖ ≤ C*‖w‖ := by
  obtain ⟨C,b⟩ := (h.prod (isCompact_sphere (0:E) 1)).exists_bound_of_continuousOn
    g.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x hx w => ?_⟩
  by_cases e : w = 0
  · have r := p x 0 w
    rw [zero_smul,zero_smul] at r
    simp only [e,r,norm_zero,mul_zero,le_refl]
  have g : 0 < ‖w‖ := norm_pos_iff.mpr e
  have t : ‖w‖⁻¹ • w ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr g),inv_mul_cancel₀ g.ne']
  have r : ‖F x (‖w‖⁻¹ • w)‖ ≤ C := b (x,‖w‖⁻¹ • w) ⟨hx,t⟩
  rw [p,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr g)] at r
  rw [mul_comm (max C 0)]
  exact (inv_mul_le_iff₀ g).mp (r.trans (le_max_left _ _))

theorem reaction_bound (ε : ℝ) (a : Vec) {K : Set Vec} (h : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ w, ‖reaction ε a x w‖ ≤ C*‖w‖ :=
  homogeneous_bound _ (reaction_smul ε a) (reaction_cont ε a) h

theorem flat_bound {u : Vec → Fiber} (p : Test u) {ε : ℝ} (h : D ε u = 0)
    (a : Vec) {K : Set Vec} (b : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖radial a x (flatD u x)‖^2 ≤ C * ‖u x‖^2 := by
  obtain ⟨C,hC,q⟩ := reaction_bound ε a b
  refine ⟨C^2,sq_nonneg _,fun x hx => ?_⟩
  have z : flatD u x + ∑ i, G i (potential ε i x (u x)) = 0 := by
    have g := congrFun h x
    simpa only [D,covariant_split p,map_add,sum_add_distrib,Pi.zero_apply,flatD] using g
  rw [eq_neg_of_add_eq_zero_left z,map_neg,norm_neg,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (q x hx (u x)) _

#print axioms XuGap.MagneticGrid.Regularity.reaction
#print axioms XuGap.MagneticGrid.Regularity.reaction_cont
#print axioms XuGap.MagneticGrid.Regularity.reaction_smul
#print axioms XuGap.MagneticGrid.Regularity.homogeneous_bound
#print axioms XuGap.MagneticGrid.Regularity.reaction_bound
#print axioms XuGap.MagneticGrid.Regularity.flat_bound

end XuGap.MagneticGrid.Regularity
