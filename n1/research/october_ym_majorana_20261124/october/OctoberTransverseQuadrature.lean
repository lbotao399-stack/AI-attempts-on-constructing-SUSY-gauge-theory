-- SPDX-License-Identifier: Apache-2.0
import OctoberMomentumQuadrature
import YM.Next.STATIONARY.OneLoop.MomentumIntegral

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Stationary.Audience YM.Lattice YM.Bloch YM.Laurent YM.Precision
open YM.Wilson YM.Exterior MeasureTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise ContDiff

/-- The real four-dimensional zero mode in the original angular cube.  Its
    normalization and half-open domain are those of the published integral.
    The coordinate change follows YM.Stationary.guildDraw. -/
private theorem stock_cube (Q : Momentum → ℂ)
    (compat : ∀ x : Track, veils Q 0 (dress Axis x) = Q (walk Axis x)) :
    stock Q = (cartWeight:ℂ) * ∫ p : Gaia in boundsEarth, Q (axes (exileE p)) := by
  let c := 2*Real.pi
  have hc : 0<c := by unfold c; positivity
  let g := veils Q 0
  have hf : stock Q = ∫ p, g p ∂globe Axis := by
    change (∫ u, UnitAddTorus.mFourier (- (0 : Axis → ℤ)) u • g u ∂globe Axis) = _
    simp [UnitAddTorus.mFourier_zero]
  let a (_ : Axis) := - (1/2:ℝ)
  let S : Set Track := {x | ∀ i,x i ∈ Set.Ioc (a i) (a i+1)}
  have at_x (x : Track) : g (dress Axis x) = Q (axes (c • x)) := by
    rw [show g (dress Axis x) = _ from compat x]
    congr 1
    ext1 i
    simp [c,axes,walk]
  have hS : c • S = cradle := by
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    have hi i : p i/c ∈ Set.Ioc (a i) (a i+1) ↔ p i ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Set.mem_Ioc,Set.mem_Ioc,lt_div_iff₀ hc,div_le_iff₀ hc]
      unfold a c
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    change (∀ i,(c⁻¹ • p) i ∈ _) ↔ ∀ i,_
    simp only [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,hi]
  rw [hf,show (∫ p, g p ∂globe Axis) = ∫ p in S, g (dress Axis p) from UnitAddTorus.integral_preimage g a]
  simp_rw [at_x]
  change (∫ x : Track in S, (Q ∘ axes) (c • x)) = _
  rw [Measure.setIntegral_comp_smul_of_pos (f:=Q ∘ axes) volume S hc]
  rw [show Module.finrank ℝ Track = 4 from Module.finrank_fin_fun ℝ,hS]
  have measure : Measure.map exileE volume = volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp Axis).map_eq
  rw [← measure,setIntegral_map_equiv]
  simp only [Complex.real_smul]
  rfl

/-- The angular torus derivative appearing in the transverse slope is smooth
    in the actual real internal momentum at every fixed positive regulator. -/
theorem transverse_derivative_smooth {G : Gauge} {F : Award G} {σ C : ℝ}
    (b : G.ColorIndex) (firm : ∀ i j, Firm σ C (starTrack (F i j))) :
    ContDiff ℝ ω (keelRay F b) := by
  let k : Fslot G := (coord 1,b)
  let A := F k k
  let Y : ℝ × Gaia → ℂ := fun z => A (axes (z.1 • step (0:Axis))) (axes (exileE z.2))
  have smooth : ContDiff ℝ ω Y := stroll_size (firm k k)
  have ray (x : Gaia) : keelRay F b (exileE x) = (1/2:ℂ) * plunge (plunge Y) (0,x) := by
    unfold keelRay strolls
    rw [plunge_dive]
    rfl
  have h : ContDiff ℝ ω (fun x : Gaia => keelRay F b (exileE x)) := by
    simp_rw [ray]
    exact contDiff_const.mul ((plunge_green _ (plunge_green _ smooth)).comp (contDiff_const.prodMk contDiff_id))
  exact h.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.contDiff

/-- The half second derivative of the same complex trace at zero external
    momentum has exactly the published real zero mode. -/
theorem transverse_stock_eq_alpha {G : Gauge} {F : Award G} {σ C : ℝ}
    (b : G.ColorIndex) (firm : ∀ i j, Firm σ C (starTrack (F i j))) :
    (stock (fun q => (1/2:ℂ) * flareY 2 (fun t =>
      F (coord 1,b) (coord 1,b) (axes (t • (step (0:Axis) : Track))) q))).re =
        alphaPay b (profitable F) := by
  let k : Fslot G := (coord 1,b)
  let A := F k k
  let Q (q : Momentum) := (1/2:ℂ) * flareY 2 (fun t => A (axes (t • (step (0:Axis) : Track))) q)
  have section_firm (t : ℝ) : Firm σ C (A (axes (t • (step (0:Axis) : Track)))) :=
    stock_take A (firm k k) (Work.F07.realStrip _ (firm k k).width_pos (axes_real _))
  have compat (x : Track) : veils Q 0 (dress Axis x) = Q (walk Axis x) := by
    unfold veils Q
    simp only [zero_add]
    congr 2
    funext t
    have he := (section_firm t).1.steps ((section_firm t).in_range (p:=0) (by simp)) x
    simpa [veils] using he
  change (stock Q).re = _
  rw [stock_cube Q compat,polar_clock firm b]
  rw [show (∫ x in boundsEarth, (keelRay F b (exileE x)).re) = _ from integral_re (astute _ (keel_hold b firm))]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

/-- A bound on the four real derivatives of the actual published transverse
    integrand compares its finite Fourier grid directly to the coefficient
    alphaPay, retaining its Taylor factor 1/2 and the original normalization. -/
theorem transverse_grid_to_alpha {G : Gauge} {F : Award G} {σ C : ℝ}
    (b : G.ColorIndex) (firm : ∀ i j, Firm σ C (starTrack (F i j)))
    (n : Side) (K : ℝ≥0)
    (coordinate_bound : ∀ (x : Track) (i : Axis), ‖fderiv ℝ (keelRay F b) x (step i)‖ ≤ K) :
    |(shop n (fun q => (1/2:ℂ) * flareY 2 (fun t =>
      F (coord 1,b) (coord 1,b) (axes (t • (step (0:Axis) : Track))) q))).re -
        alphaPay b (profitable F)| ≤ (4 * (K:ℝ)) * Real.pi / n.val := by
  let k : Fslot G := (coord 1,b)
  let A := F k k
  let Q (q : Momentum) := (1/2:ℂ) * flareY 2 (fun t => A (axes (t • (step (0:Axis) : Track))) q)
  have section_firm (t : ℝ) : Firm σ C (A (axes (t • (step (0:Axis) : Track)))) :=
    stock_take A (firm k k) (Work.F07.realStrip _ (firm k k).width_pos (axes_real _))
  have periodic (x : Corn Axis) (z : Cover) : Q (walk Axis x + reciprocal z) = Q (walk Axis x) := by
    unfold Q
    congr 2
    funext t
    apply (section_firm t).1.reset
    intro i
    simpa [walk] using (section_firm t).width_pos
  have normalized : (stock Q).re = alphaPay b (profitable F) := transverse_stock_eq_alpha b firm
  have bound := momentum_quadrature_of_partials n Q K periodic
    ((transverse_derivative_smooth b firm).differentiable (by simp)) coordinate_bound
  change |(shop n Q).re - alphaPay b (profitable F)| ≤ _
  rw [← normalized,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans bound

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.transverse_derivative_smooth
#print axioms OctoberRecovery.Stationary.transverse_stock_eq_alpha
#print axioms OctoberRecovery.Stationary.transverse_grid_to_alpha
