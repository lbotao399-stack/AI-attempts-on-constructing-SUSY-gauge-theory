import EuclideanCut
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Removing the intermediate energy cutoff at nonzero Euclidean time

The point-field polynomial bound is paid twice and is dominated by
the exponential on each unit interval. The limit holds in operator norm
along all real cuts with both external energies bounded.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open UniformGradient

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

theorem unit_limit {A : Type} [MetricSpace A] [CompleteSpace A]
    (F : ℝ → A) {g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ᶠ n : ℕ in atTop, ∀ e : ℝ, n ≤ e → e ≤ n+1 → dist (F n) (F e) ≤ g n) :
    ∃ a, Tendsto F atTop (𝓝 a) := by
  have hs : Summable (fun n : ℕ => dist (F n) (F n.succ)) := by
    apply Summable.of_norm_bounded_eventually g hg
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
    exact hn n.succ (by simp) (by simp)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := fun n => F n) hs)
  refine ⟨a,(ha.comp tendsto_nat_floor_atTop).congr_dist ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hg.tendsto_atTop_zero.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ), tendsto_nat_floor_atTop.eventually h] with e he hn
  exact hn e (Nat.floor_le he) (Nat.lt_floor_add_one e).le

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : JointSpectrum H} {d : ℝ}

theorem middle_limit (A : ℝ → H →L[ℂ] H) (x : FourMomentum) (hx : x.1 ≠ 0)
    (h : ∀ {a b}, a ≤ b → J.cut a * A b * J.cut a = A a)
    {C : ℝ} (k : ℕ) (hc : 0 ≤ C)
    (cost : ∀ e, 0 ≤ e → ‖A e‖ ≤ C * (1+e)^k) :
    ∃ B, Tendsto (middle_product J A x d) atTop (𝓝 B) := by
  apply unit_limit _ ((Real.summable_pow_mul_exp_neg_nat_mul (k*2) (abs_pos.mpr hx)).mul_left
    ((C * (3:ℝ)^k)^2))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop d),eventually_ge_atTop (1:ℕ)] with n hn h1
  intro e he hu
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have he' : 0 ≤ e := by linarith
  have a := (cost e he').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 3*n) k) hc)
  rw [dist_comm,dist_eq_norm]
  refine (middle_bound A x h hn he).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) a 2)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow (3:ℝ),pow_mul (↑n:ℝ) k 2]
  ring

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L] {Z₀ : ContinuumSector J L ι}
    {F : PointMultiplet Z₀.fields.susy V τ} {φ : V}

theorem scalar_product_limit (C : MultipletChart Z₀ F) (s : PointScalar F φ)
    (x : FourMomentum) (hx : x.1 ≠ 0) (d : ℝ) :
    ∃ B, Tendsto (middle_product J (C.full φ) x d) atTop (𝓝 B) := by
  let A := Z₀.fields.form (C.label false φ)
  refine middle_limit _ _ hx ?_ (fieldDegree A) (fieldConstant_nonneg A) ?_
  · intro a b hab
    rw [C.single s.even,C.single s.even]
    exact physicalPoint_nested A hab 0
  intro e he
  rw [C.single s.even]
  exact physicalPoint_bound A he 0

#print axioms XuGap.EnergyUnits.unit_limit
#print axioms XuGap.EnergyUnits.middle_limit
#print axioms XuGap.EnergyUnits.scalar_product_limit
end EnergyUnits
end XuGap
