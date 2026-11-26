-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.OneLoop.MomentumIntegral
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Lattice YM.Bloch YM.Laurent Finset MeasureTheory Filter
open scoped BigOperators Topology NNReal _root_.Pointwise

/-- On the real section, integer reciprocal periods identify the same torus point. -/
private lemma veils_real (F : Momentum → ℂ)
    (periodic : ∀ (x : Corn Axis) (z : Cover), F (walk Axis x + reciprocal z) = F (walk Axis x))
    (x : Corn Axis) : veils F 0 (dress Axis x) = F (walk Axis x) := by
  let y := (fashion Axis (dress Axis x)).choose
  have eq : dress Axis x = dress Axis y := (fashion Axis (dress Axis x)).choose_spec.symm
  have coord (i : Axis) : ∃ j : ℤ, x i = y i + j := by
    obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp
      (show (x i : UnitAddCircle) = (y i : UnitAddCircle) from congr_fun eq i))
    simp only [zsmul_eq_mul,mul_one] at hj
    exact ⟨j,by linarith⟩
  choose z hz using coord
  change F (0 + walk Axis y) = _
  rw [zero_add,show walk Axis x = walk Axis y + reciprocal z by
    ext1 i
    simp only [walk,reciprocal,Pi.add_apply,hz,Complex.ofReal_add,Complex.ofReal_intCast,mul_add],
    periodic]

private lemma dress_add (x y : Corn Axis) : dress Axis (x+y) = dress Axis x + dress Axis y := by
  funext i
  exact map_add (QuotientAddGroup.mk' _) _ _

/-- The finite Fourier grid is an additive subgroup of the unit-period torus.
    Rounding on its real cover gives radius 1/(2n) in the product sup norm. -/
private theorem grid_tolerance (F : Momentum → ℂ)
    (periodic : ∀ (x : Corn Axis) (z : Cover), F (walk Axis x + reciprocal z) = F (walk Axis x))
    (section_cont : Continuous (fun x : Corn Axis => F (axes x))) (ε : ℝ) (pos : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ n : Side,(1/2:ℝ)/n.val<δ → ‖shop n F-stock F‖≤ε := by
  classical
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have physical (x : Corn Axis) : walk Axis x = axes (c • x) := by
    ext1 i
    simp [walk,axes,c]
  let f := veils F 0
  have evaluate (x : Corn Axis) : f (dress Axis x) = F (axes (c • x)) :=
    (veils_real F periodic x).trans (congr_arg F (physical x))
  have cf : Continuous f := by
    rw [(dressed Axis).continuous_iff]
    simpa only [Function.comp_def,evaluate] using section_cont.comp (show Continuous (fun x : Corn Axis => c • x) by fun_prop)
  let hom : Corn Axis →+ Rim Axis :=
    { toFun:=dress Axis, map_zero':=by funext i; change ((0:ℝ):UnitAddCircle) = 0; simp, map_add':=dress_add }
  have hu : UniformContinuous (f ∘ hom) := (CompactSpace.uniformContinuous_of_continuous cf).comp
    (uniformContinuous_of_continuousAt_zero hom (dressed Axis).continuous.continuousAt)
  obtain ⟨δ,hd,osc⟩ := (Metric.uniformContinuous_iff.mp hu) ε pos
  refine ⟨δ,hd,?_⟩
  intro n close
  have hn : 0 < (n.val : ℝ) := side_pos n
  let grid (p : Site n) : Rim Axis := fun i => ZMod.toAddCircle (p i)
  let rep (p : Site n) : Corn Axis := fun i => (lift p i : ℝ) / n.val
  have gr (p : Site n) : grid p = dress Axis (rep p) := by
    funext i
    change ZMod.toAddCircle (p i) = ↑((lift p i : ℝ) / n.val)
    rw [← ZMod.toAddCircle_intCast, lift, ZMod.coe_valMinAbs]
  have plus (p q : Site n) : grid (p+q) = grid p + grid q := by
    funext i
    exact map_add ZMod.toAddCircle _ _
  have site (p : Site n) : f (grid p) = F (mon p) := by
    rw [gr,evaluate]
    apply congr_arg F
    ext1 i
    simp [mon,rep,axes,reciprocal,c,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  let avg (u : Rim Axis) := (cents n : ℂ)⁻¹ * ∑ p : Site n, f (u + grid p)
  have at_zero : avg 0 = shop n F := by simp [avg,shop,site]
  have cap : (cents n : ℂ) ≠ 0 := by exact_mod_cast (cents_pos (m:=n)).ne'
  have shifted (u : Rim Axis) (q : Site n) : avg (u + grid q) = avg u := by
    unfold avg
    congr 1
    have eq := Equiv.sum_comp (Equiv.addLeft q) (fun p => f (u + grid p))
    change (∑ i, f (u + grid (q+i))) = _ at eq
    simpa only [plus,add_assoc] using eq
  have integrable (p : Site n) : Integrable (fun u => f (u + grid p)) (globe Axis) :=
    (cf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have havg : Integrable avg (globe Axis) :=
    (integrable_finsetSum _ fun p _ => integrable p).const_mul _
  have haar : (∫ u, avg u ∂globe Axis) = stock F := by
    unfold avg
    rw [integral_const_mul,integral_finsetSum _ (fun p _ => integrable p)]
    simp_rw [integral_add_right_eq_self]
    have unweight : (∫ u, f u ∂globe Axis) = stock F := by
      change _ = ∫ u, UnitAddTorus.mFourier (- (0 : Axis → ℤ)) u • f u ∂globe Axis
      simp [UnitAddTorus.mFourier_zero]
    simp [unweight,cents] at cap ⊢
  have within (u : Rim Axis) : ‖avg 0 - avg u‖ ≤ ε := by
    obtain ⟨x,rfl⟩ := fashion Axis u
    let z : Cover := fun i => round ((n.val : ℝ) * x i)
    let r : Corn Axis := fun i => x i - (z i : ℝ) / n.val
    have recenter : dress Axis x = dress Axis r + grid (wrap n z) := by
      funext i
      change ↑(x i) = (↑(r i) : UnitAddCircle) + ZMod.toAddCircle (z i : ZMod n.val)
      rw [ZMod.toAddCircle_intCast,← AddCircle.coe_add]
      congr 1
      simp [r]
    have radius : ‖r‖ ≤ (1/2 : ℝ) / n.val := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change |x i - (z i : ℝ) / n.val| ≤ _
      rw [show x i - (z i : ℝ) / n.val = ((n.val : ℝ) * x i - (z i : ℝ)) / n.val by field_simp, abs_div,abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_sub_round _) hn.le
    rw [recenter,shifted]
    have point (p : Site n) : ‖f (grid p) - f (dress Axis r + grid p)‖ ≤ ε := by
      rw [gr,← dress_add]
      have near : dist (rep p) (r+rep p)<δ := by
        rw [dist_eq_norm,sub_add_cancel_right,norm_neg]
        exact radius.trans_lt close
      rw [←dist_eq_norm]; exact (osc near).le
    unfold avg
    simp only [zero_add,← mul_sub,← sum_sub_distrib,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (cents_pos (m:=n)).le]
    calc
      _ ≤ (cents n)⁻¹ * ∑ _ : Site n, ε :=
        mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun p _ => point p))
          (inv_nonneg.mpr cents_pos.le)
      _ = _ := by simp [cents]
  have diff : avg 0 - stock F = ∫ u, (avg 0 - avg u) ∂globe Axis := by
    rw [integral_sub (integrable_const _) havg,haar]
    simp
  rw [← at_zero,diff]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall within)).trans_eq (by simp)

private theorem cube_stock (F : Momentum → ℂ)
    (periodic : ∀ (x : Corn Axis) (z : Cover), F (walk Axis x + reciprocal z) = F (walk Axis x)) :
    stock F = (cartWeight:ℂ)*∫ x:Gaia in boundsEarth,F (axes (exileE x)) := by
  let c := 2*Real.pi
  have hc : 0<c := by dsimp [c]; positivity
  let g := veils F 0
  have hf : stock F=∫ u,g u ∂globe Axis := by
    change (∫ u, UnitAddTorus.mFourier (-(0:Axis→ℤ)) u • g u ∂globe Axis)=_
    simp [UnitAddTorus.mFourier_zero]
  have he (x : Track) : g (dress Axis x)=F (axes (c • x)) := by
    rw [show g (dress Axis x)=F (walk Axis x) from veils_real F periodic x]
    congr 1
    funext i
    simp [c,walk,axes]
  let a (_ : Axis) := - (1/2:ℝ)
  let S : Set Track:= {x | ∀ i,x i∈Set.Ioc (a i) (a i+1)}
  have hS : c • S=cradle := by
    ext p; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne'];
    have he i : p i/c ∈ Set.Ioc (a i) (a i+1) ↔ p i ∈ Set.Ioc (-Real.pi) Real.pi := by rw [Set.mem_Ioc,Set.mem_Ioc, lt_div_iff₀ hc,div_le_iff₀ hc]; unfold a c; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    change (∀ i, (c⁻¹ • p) i∈ _)↔∀ i,_
    simp only [Pi.smul_apply,smul_eq_mul, inv_mul_eq_div,he]
  rw [hf,show (∫ p,g p ∂globe Axis)= ∫ p in S,g (Laurent.dress _ p) from UnitAddTorus.integral_preimage g a]
  simp_rw [he];
  change (∫ x : Track in S, (F ∘ axes) (c • x))= _
  rw [Measure.setIntegral_comp_smul_of_pos (f:= F ∘ axes) volume S hc]
  rw [show Module.finrank ℝ Track=4 from Module.finrank_fin_fun ℝ, hS]
  let T := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp Axis
  have h : Measure.map exileE volume=volume := T.map_eq
  rw [← h,setIntegral_map_equiv]; simp only [Complex.real_smul]; rfl
/-- At each fixed continuous periodic real section the original finite Bloch grid
    converges to its normalized cube integral, along every diverging side sequence. -/
theorem continuous_bloch_grid (F : Momentum→ℂ)
    (periodic : ∀ (x : Corn Axis) (z : Cover), F (walk Axis x + reciprocal z)=F (walk Axis x))
    (section_cont : Continuous (fun x : Track => F (axes x)))
    (m : ℕ→Side) (unbounded : Tendsto (fun i=>(m i).val) atTop atTop) :
    Tendsto (fun i=>shop (m i) F) atTop
      (𝓝 ((cartWeight:ℂ)*(∫ x : Gaia in boundsEarth,F (axes (exileE x))))) := by
  rw [← cube_stock F periodic]
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨δ,hd,small⟩ := grid_tolerance F periodic section_cont (ε/2) (half_pos pos)
  have growth : Tendsto (fun i=>((m i).val:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp unbounded
  have vanish : Tendsto (fun i=>(1/2:ℝ)/(m i).val) atTop (𝓝 0) := growth.const_div_atTop _
  filter_upwards [vanish.eventually_lt_const hd] with i hi
  rw [dist_eq_norm]
  exact (small (m i) hi).trans_lt (half_lt_self pos)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.continuous_bloch_grid
