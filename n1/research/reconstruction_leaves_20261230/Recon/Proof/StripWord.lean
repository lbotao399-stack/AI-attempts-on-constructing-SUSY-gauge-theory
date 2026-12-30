import Recon.Compose.Fixed
import Recon.Proof.StripWordLeft
import Recon.Proof.FamilyIntegral
import Recon.Proof.ProductFunction
import Recon.Proof.ShiftFamily
import Recon.Proof.Exchange
import Recon.Proof.Damping
import Recon.Proof.ChainLimit
import LatticeDag.Checks.SectorModel

/-! # The node `StripWord`, from `WedgeKernels`

`W u z = ⟪u, Φ (R z)⟫` and `q t = Φ (K (t, 0))`, where `Φ` is the product of the fields as one map of a test function of all points.
On an edge of the strip the
damped family `Φ (K (t, ε))` is the average of `W u` near the real points moved by the boost, so its limit is the word with the carried tests. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.StripW

open Fixed

/-- One linear map of determinant `±1` in every point preserves the integral. -/
theorem integral_each (L : E4 ≃L[ℝ] E4) (d : |LinearMap.det (L : E4 →ₗ[ℝ] E4)| = 1) {n : ℕ} (F : (Fin n → E4) → ℂ) :
    ∫ x : Fin n → E4, F (fun j => L (x j)) = ∫ x, F x := by
  have d0 : LinearMap.det (L : E4 →ₗ[ℝ] E4) ≠ 0 := fun h => by rw [h] at d; simp at d
  have m : MeasurePreserving L (volume : Measure E4) volume := by
    refine ⟨L.continuous.measurable, ?_⟩
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4) d0
    rw [abs_inv, d, inv_one, ENNReal.ofReal_one, one_smul] at this
    exact this
  exact (volume_preserving_pi fun _ : Fin n => m).integral_comp (Homeomorph.piCongrRight fun _ : Fin n => L.toHomeomorph).measurableEmbedding F

theorem det_refl : |LinearMap.det (reflE : E4 →ₗ[ℝ] E4)| = 1 := by
  have e : (reflE : E4 →ₗ[ℝ] E4) ∘ₗ (reflE : E4 →ₗ[ℝ] E4) = LinearMap.id := LinearMap.ext refl_refl
  have := congrArg LinearMap.det e
  rw [LinearMap.det_comp, LinearMap.det_id] at this
  rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]

/-- On an edge of the strip the boost is a real linear map that preserves the integral. -/
theorem edge_map {t : ℂ} (ht : t ∈ edge) : ∃ L : E4 ≃L[ℝ] E4, |LinearMap.det (L : E4 →ₗ[ℝ] E4)| = 1 ∧
    ∀ {n : ℕ} (x : Fin n → E4), cboost 2 t (re4 x) = re4 fun j => L (x j) := by
  rcases ht with h | h
  · have e : t = (t.re : ℂ) := Complex.ext rfl (by simpa using h)
    exact ⟨Lorentz.lorE (bz t.re), Model.det_lorentz _, fun x => by rw [e]; exact cb_real _ x⟩
  · have e : t = (t.re : ℂ) + Real.pi * I := Complex.ext (by simp) (by simpa using h)
    refine ⟨reflE.trans (Lorentz.lorE (bz t.re)), ?_, fun x => by rw [e, cb_pi]; simpa using cb_real t.re fun j => refl (x j)⟩
    have : ((reflE.trans (Lorentz.lorE (bz t.re)) : E4 ≃L[ℝ] E4) : E4 →ₗ[ℝ] E4) = lorentz (bz t.re) ∘ₗ (reflE : E4 →ₗ[ℝ] E4) := rfl
    rw [this, LinearMap.det_comp, abs_mul, det_refl, Model.det_lorentz, one_mul]

theorem edge_cl {t : ℂ} (ht : t ∈ edge) : t ∈ cl := by
  rcases ht with h | h <;> simp [cl, h, Real.pi_pos.le]

/-- No points: every function is constant. -/
theorem word_zero (T : Theory) (V : Fin 0 → T.L) : ∃ W : T.H → (Fin 0 → Fin 4 → ℂ) → ℂ,
    (∀ u ∈ Inv T, DifferentiableOn ℂ (W u) (tube 0) ∧ ∀ h : Fin 0 → Test, (∀ j, HasCompactSupport (h j)) →
      Tendsto (fun ε : ℝ => ∫ x : Fin 0 → E4, W u (lift ε (re4 x)) * ∏ j, h j (x j)) (𝓝[>] 0) (𝓝 ⟪u, (wd T V h : T.H)⟫_ℂ)) ∧
    ∀ h, Wedge h → ∃ q : ℂ → T.H, ContinuousOn q cl ∧ ∀ u ∈ Inv T, DifferentiableOn ℂ (fun t => ⟪u, q t⟫_ℂ) Fixed.op ∧
      (∀ t ∈ Fixed.op, ⟪u, q t⟫_ℂ = ∫ x : Fin 0 → E4, (∏ j, h j (x j)) * W u (cboost 2 t (re4 x))) ∧
      ∀ t ∈ edge, ∀ h', Carried t h h' → ⟪u, q t⟫_ℂ = ⟪u, (wd T V h' : T.H)⟫_ℂ := by
  have v : (volume : Measure (Fin 0 → E4)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac _
  have w0 (h : Fin 0 → Test) : wd T V h = T.Ω := by simp [wd]
  exact ⟨fun u _ => ⟪u, (T.Ω : T.H)⟫_ℂ, fun u _ => ⟨differentiableOn_const _, fun h _ => by simp [v, w0]⟩, fun h _ =>
    ⟨fun _ => T.Ω, continuousOn_const, fun u _ => ⟨differentiableOn_const _, fun t _ => by simp [v], fun t _ h' _ => by rw [w0]⟩⟩⟩

/-- **The node `StripWord`**, from `WedgeKernels`. -/
theorem _root_.Recon.Fixed.stripWord_of (hK : WedgeKernels) : StripWord := by
  intro T hT n V
  rcases n with _ | n
  · exact word_zero T V
  obtain ⟨β, β1, κ, hκ, ρ, ρ1, hR⟩ := hK
  obtain ⟨R, -, dR, bR, hW⟩ := hR n
  obtain ⟨Φ, hΦ⟩ := Ins.exists_smearing hT.laws V
  have hX : Exchange := exchange_of familyIntegral shiftFamily
  -- the boundary value, for all tests
  have bv (u) (hu : u ∈ Inv T) (h : Fin (n + 1) → Test) : Tendsto (fun ε : ℝ => ∫ x : Fin (n + 1) → E4,
      ⟪u, Φ (R (lift ε (re4 x)))⟫_ℂ * ∏ j, h j (x j)) (𝓝[>] 0) (𝓝 ⟪u, (wd T V h : T.H)⟫_ℂ) := by
    refine (chain_lim (chainLimit_of damping) hT u β1 hκ V h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε ε0
    exact (at_eps productFunction attach shiftFamily hX hT hu V Φ hΦ ρ1 bR h ε0).symm
  refine ⟨fun u z => ⟪u, Φ (R z)⟫_ℂ, fun u hu => ⟨dR ((innerSL ℂ u).comp Φ), fun h _ => bv u hu h⟩, fun h hh => ?_⟩
  obtain ⟨K, cK, dK, eK⟩ := hW h hh
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun t => Φ (K (t, 0)), Φ.continuous.comp_continuousOn (cK.comp (by fun_prop) fun t ht => ⟨ht, z0⟩), fun u hu =>
    ⟨dK ((innerSL ℂ u).comp Φ), fun t ht => ?_, fun t ht h' c => ?_⟩⟩
  · have l (z : Fin (n + 1) → Fin 4 → ℂ) : lift 0 z = z := by funext j μ; simp [Fixed.lift]
    have := eK t ⟨ht.1.le, ht.2.le⟩ 0 z0 (Or.inl ht) ((innerSL ℂ u).comp Φ)
    simp only [l] at this
    exact this
  · obtain ⟨L, dL, hL⟩ := edge_map ht
    have tc := edge_cl ht
    -- both sides are the limit of the damped family
    have a : Tendsto (fun ε : ℝ => ⟪u, Φ (K (t, ε))⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪u, Φ (K (t, 0))⟫_ℂ) := by
      have c1 : ContinuousOn (fun ε : ℝ => ⟪u, Φ (K (t, ε))⟫_ℂ) (Icc 0 1) :=
        ((innerSL ℂ u).comp Φ).continuous.comp_continuousOn (cK.comp (by fun_prop) fun ε he => ⟨tc, he⟩)
      refine (c1 0 z0).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε he using ⟨he.1.le, he.2.le⟩
    refine tendsto_nhds_unique (a.congr' ?_) (bv u hu h')
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε he
    refine (eK t tc ε ⟨he.1.le, he.2.le⟩ (Or.inr he.1) ((innerSL ℂ u).comp Φ)).trans ?_
    refine Eq.trans ?_ (integral_each L dL fun x => ⟪u, Φ (R (lift ε (re4 x)))⟫_ℂ * ∏ j, h' j (x j))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have p : ∏ j, h' j (L (x j)) = ∏ j, h j (x j) := Finset.prod_congr rfl fun j _ => c x (fun j => L (x j)) (hL x).symm j
    simp only [hL, p]
    exact mul_comm _ _

example : WedgeKernels → StripWord := stripWord_of

end Recon.StripW
