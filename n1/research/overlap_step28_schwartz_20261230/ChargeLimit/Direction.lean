import ChargeLimit.Frames
import ChargeLimit.Momentum
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Strong momentum in arbitrary spacetime directions. Only axial
derivatives on the declared field domain and strong continuity are
used to differentiate the joint translation representation. -/
noncomputable section
open Paper Filter Complex Matrix
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical.Frames

variable {T : QuantumTheory}

def travel (x : X) (v : T.H) (t : ℝ) := T.poincare (t • x) 1 v

lemma travel_zero (W : IsWightman T) (x : X) (v : T.H) : travel (T:=T) x v 0 = v := by
  simp [travel,W.poincare_one]

lemma travel_cont (W : IsWightman T) (x : X) (v : T.H) :
    Continuous (travel (T:=T) x v) :=
  (W.poincare_continuous v).comp ((continuous_id.smul continuous_const).prodMk continuous_const)

lemma travel_add (W : IsWightman T) (x y : X) (v : T.H) (t : ℝ) :
    travel (T:=T) (x+y) v t = travel (T:=T) x (travel (T:=T) y v t) t := by
  have he := W.poincare_mul (t • x) (t • y) 1 1
  rw [lorentz_one,one_mulVec,one_mul] at he
  unfold travel
  rw [smul_add,← show (T.poincare (t • y) 1).trans (T.poincare (t • x) 1) =
    T.poincare (t • x + t • y) 1 from he.symm]
  rfl

lemma travel_limit (W : IsWightman T) (x : X) {f : ℝ → T.H} {b : T.H}
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 b)) :
    Tendsto (fun t => T.poincare (t • x) 1 (f t)) (𝓝[≠] 0) (𝓝 b) := by
  have hc := ((travel_cont W x b).tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  rw [travel_zero W] at hc
  rw [tendsto_iff_dist_tendsto_zero] at hf hc ⊢
  have h := hf.add hc
  rw [add_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro t
  apply (dist_triangle _ (T.poincare (t • x) 1 b) _).trans
  rw [(T.poincare (t • x) 1).isometry.dist_eq]
  exact le_rfl

lemma travel_deriv_add (W : IsWightman T) {x y : X} {v a b : T.H}
    (hx : HasDerivAt (travel (T:=T) x v) a 0)
    (hy : HasDerivAt (travel (T:=T) y v) b 0) :
    HasDerivAt (travel (T:=T) (x+y) v) (a+b) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hx.tendsto_slope_zero.add (travel_limit W x hy.tendsto_slope_zero)).congr'
    (Eventually.of_forall fun t => ?_)
  have he (w : T.H) : T.poincare (t • x) 1 (t⁻¹ • w) = t⁻¹ • T.poincare (t • x) 1 w :=
    ((T.poincare (t • x) 1).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul _ _
  simp only [zero_add,travel_zero W]
  rw [travel_add W x y,he,map_sub,← smul_add]
  simp only [travel]
  congr 1
  abel

def tangent (T : QuantumTheory) (μ : Fin 4) (v : T.H) := deriv (orbit T μ v) 0

lemma travel_deriv_axis (W : IsWightman T) (μ : Fin 4) (c : ℝ) (v : T.domain) :
    HasDerivAt (travel (T:=T) (c • EuclideanSpace.single μ 1) v)
      (c • tangent T μ v) 0 := by
  have hd : HasDerivAt (orbit T μ v) (tangent T μ v) ((0:ℝ)*c) := by
    rw [zero_mul]
    exact (W.momentum_domain μ _ v.property).hasDerivAt
  have h := hd.scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).mul_const c)
  unfold travel
  simpa only [one_mul,Function.comp_def,orbit,smul_smul] using h

theorem travel_deriv (W : IsWightman T) (x : X) (v : T.domain) :
    HasDerivAt (travel (T:=T) x v) (∑ μ, x μ • tangent T μ v) 0 := by
  have he : (∑ μ, x μ • EuclideanSpace.single μ (1:ℝ) : X) = x := by
    ext i
    simp [Pi.single_apply]
  conv => arg 1; rw [← he]
  generalize (Finset.univ : Finset (Fin 4)) = s
  induction s using Finset.induction_on with
  | empty =>
    unfold travel
    simp only [Finset.sum_empty,smul_zero,W.poincare_one]
    exact hasDerivAt_const _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact travel_deriv_add W (travel_deriv_axis W _ _ _) ih

end ChargeLimit.Physical.Frames
