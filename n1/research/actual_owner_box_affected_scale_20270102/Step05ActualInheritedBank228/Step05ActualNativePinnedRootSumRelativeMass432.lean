import Step05ActualNativeWeightedPinnedCoverLimit432
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Rooted/pinned actual physical tensor mass controls the relative
Taylor coefficient after summing true roots. The first numbered
slot is fixed; moving the anchor from each physical root to that
slot costs only the degree (k+1) in the exponent. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativePinnedRootSumRelativeMass432{X R S:Type}[PseudoMetricSpace X][Fintype R][Fintype S][DecidableEq S]
    {k:ℕ}(ρ C:ℝ)(hρ:0≤ρ)(a:R→X)(b:S→X)(T:R→(Fin k→S)→ℝ)(s:Fin k)(q0:S)
    (hMass:(∑x:R,∑q:Fin k→S,if q s=q0 then
      (∏t:Fin k,Real.exp (ρ*dist (a x) (b (q t))))* |T x q| else 0)≤C):
    (∑q:Fin k→S,(∏t:Fin k,Real.exp ((ρ/(k+1:ℕ))*dist (b q0) (b (q t))))*
      |if q s=q0 then ∑x:R,T x q else 0|)≤C:=by
  classical
  let η:=ρ/(k+1:ℕ)
  have hη:0≤η:=by unfold η;positivity
  have hW(x:R)(q:Fin k→S)(hq:q s=q0):
      (∏t:Fin k,Real.exp (η*dist (b q0) (b (q t))))≤
      ∏t:Fin k,Real.exp (ρ*dist (a x) (b (q t))) :=by
    rw [←Real.exp_sum,←Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hD:∑t:Fin k,dist (b q0) (b (q t))≤
        (k:ℝ)*dist (a x) (b q0)+∑t:Fin k,dist (a x) (b (q t)):=by
      calc
        _≤∑t:Fin k,(dist (a x) (b q0)+dist (a x) (b (q t))):=by
          apply Finset.sum_le_sum
          intro t _
          simpa only [dist_comm (b q0) (a x)] using dist_triangle (b q0) (a x) (b (q t))
        _=_:=by rw [Finset.sum_add_distrib];simp
    have hPin:dist (a x) (b q0)≤∑t:Fin k,dist (a x) (b (q t)):=by
      rw [←hq]
      exact Finset.single_le_sum (f:=fun t:Fin k=>dist (a x) (b (q t))) (fun _ _=>dist_nonneg) (Finset.mem_univ s)
    rw [←Finset.mul_sum,←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hD hη).trans ?_
    have hηeq:η*((k:ℝ)+1)=ρ:=by unfold η;push_cast;field_simp
    calc
      _≤η*((k:ℝ)*(∑t:Fin k,dist (a x) (b (q t)))+∑t:Fin k,dist (a x) (b (q t))):=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hPin (show (0:ℝ)≤k by positivity)) le_rfl) hη
      _= (η*((k:ℝ)+1))*(∑t:Fin k,dist (a x) (b (q t))):=by ring
      _=ρ*(∑t:Fin k,dist (a x) (b (q t))):=by rw [hηeq]
  calc
    _≤∑q:Fin k→S,∑x:R,if q s=q0 then
      (∏t:Fin k,Real.exp (ρ*dist (a x) (b (q t))))* |T x q| else 0:=by
      apply Finset.sum_le_sum
      intro q _
      by_cases hq:q s=q0
      · simp only [hq,if_true]
        let W:=∏t:Fin k,Real.exp (η*dist (b q0) (b (q t)))
        have hW0:0≤W:=by unfold W;positivity
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hW0).trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right (hW x q hq) (abs_nonneg _))
      · simp [hq]
    _≤C:=by rw [Finset.sum_comm];exact hMass
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedRootSumRelativeMass432
