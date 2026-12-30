import Recon.Proof.StepAny
import Recon.Proof.FieldApprox
import LatticeDag.Checks.SectorModel

/-! # The node `FieldMoves`

On the vectors `A k V z` and for compact supports: `StepAny` in the direction `e₀` before the Lorentz map and in the direction `B e₀` after it.
Then all smooth vectors, by `field_star` and density, and all test functions, by `exists_field_cut`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.LorField

theorem inv_left (B : SL2) (x : E4) : lorentz B⁻¹ (lorentz B x) = x := by rw [Lorentz.lorentz_mul, inv_mul_cancel, Lorentz.lorentz_one]

theorem inv_right (B : SL2) (x : E4) : lorentz B (lorentz B⁻¹ x) = x := by rw [Lorentz.lorentz_mul, mul_inv_cancel, Lorentz.lorentz_one]

/-- The Lorentz maps preserve the integral. -/
theorem integral_lor (B : SL2) (F : E4 → ℂ) : ∫ x, F (lorentz B x) = ∫ x, F x := by
  have d : LinearMap.det (lorentz B) ≠ 0 := fun h => by have := Model.det_lorentz B; rw [h] at this; simp at this
  have m : MeasurePreserving (lorentz B) (volume : Measure E4) volume := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4) d, abs_inv, Model.det_lorentz]
    simp
  exact m.integral_comp (Lorentz.lorE B).toHomeomorph.measurableEmbedding F

/-- The test function on the moved points. -/
def push (B : SL2) : Test →L[ℂ] Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Lorentz.lorE B⁻¹)

theorem push_apply (B : SL2) (h : Test) (x : E4) : push B h x = h (lorentz B⁻¹ x) := rfl

theorem push_eq {B : SL2} {h h' : Test} (e : ∀ x, h' (lorentz B x) = h x) : h' = push B h := by
  ext x; rw [push_apply, ← e, inv_right]

theorem push_compact (B : SL2) {h : Test} (c : HasCompactSupport h) : HasCompactSupport (push B h) :=
  c.comp_homeomorph (Lorentz.lorE B⁻¹).toHomeomorph

/-- The Lorentz map at a real point plus `iσ` times a real vector. -/
theorem clor_pt (B : SL2) {k : ℕ} (σ : ℝ) (n x : E4) (z : Fin k → Fin 4 → ℂ) :
    clor B (Any.pt (fun μ => ((σ * n μ : ℝ) : ℂ) * I) z x) = Any.pt (fun μ => ((σ * lorentz B n μ : ℝ) : ℂ) * I) (clor B z) (lorentz B x) := by
  have r : (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun μ => σ * n μ) = σ • n := rfl
  funext j μ
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [clor, Any.pt, Fin.cons_zero, add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      add_zero, zero_add]
    rw [r, map_smul]; rfl
  · simp only [clor, Any.pt, Fin.cons_succ, add_re, add_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, add_zero]
    have s : (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun μ => (z i μ).im + σ * n μ) =
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun μ => (z i μ).im) + σ • n := rfl
    rw [s, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring

/-- The conjugate of a test function. -/
def bar (h : Test) : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) h

theorem bar_apply (h : Test) (x : E4) : bar h x = conj (h x) := rfl

section
variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth} {B B' : SL2}

theorem inner_lor (U : PoincareRep T.H) (B : SL2) (u v : T.H) : ⟪u, U.lor B v⟫_ℂ = ⟪U.lor B⁻¹ u, v⟫_ℂ := by
  rw [← (U.lor B⁻¹).inner_map_map u]
  congr 1
  change (U.lor B⁻¹ * U.lor B) v = v
  rw [← map_mul, inv_mul_cancel, map_one]; rfl

/-- The law for compact supports on the vectors at complex points. -/
theorem on_points (hL : TubeLorentz) (hT : Core T) (hκ : IsHeat κ) (hA : PointField T κ A) (hM : Moves T A B B') (V : T.L) {h : Test}
    (ch : HasCompactSupport h) {k : ℕ} (W : Fin k → T.L) {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k) :
    T.U.lor B (T.field V h (A k W z)) = (T.field (T.rot (B, B') V) (push B h) ⟨T.U.lor B (A k W z), PoincareRep.lor_mem (A k W z).2 B⟩ : T.H) := by
  refine ext_inner_left ℂ fun u => ?_
  have hz' := hL.1 B k z hz
  let V1 : Fin (k + 1) → T.L := Fin.cons V W
  have n0 : e0 0 = (1 : ℝ) := by simp [e0]
  have ns (s : Fin 3) : e0 s.succ = (0 : ℝ) := by simp [e0, Fin.succ_ne_zero]
  -- the direction after the Lorentz map
  have cn : 0 < lorentz B e0 0 ∧ ∑ s : Fin 3, lorentz B e0 s.succ ^ 2 < lorentz B e0 0 ^ 2 := by
    have m := hL.1 B 1 (fun _ μ => (e0 μ : ℂ) * I) (PointK.single_mem (by simp [PointK.Cone, n0, ns]))
    have := (mem_tubeP.mp m).2 0 rfl
    have e (μ) : (clor B (fun (_ : Fin 1) μ => (e0 μ : ℂ) * I) 0 μ).im = lorentz B e0 μ := by
      simp only [clor, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]; rfl
    simpa only [e] using this
  have l1 := stepAny T hT κ hκ A hA k V1 h ch e0 (by rw [n0]; exact one_pos) (by simp [n0, ns]) z hz (T.U.lor B⁻¹ u)
  have l2 := stepAny T hT κ hκ A hA k (fun j => T.rot (B, B') (V1 j)) (push B h) (push_compact B ch) (lorentz B e0) cn.1 cn.2 (clor B z) hz' u
  have v0 : (A k (fun j => T.rot (B, B') (V1 j.succ)) (clor B z)) = ⟨T.U.lor B (A k W z), PoincareRep.lor_mem (A k W z).2 B⟩ :=
    Subtype.ext (hM k W z hz).symm
  rw [v0] at l2
  rw [inner_lor]
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ : 0 < σ := hσ
  rw [← integral_lor B]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have m : Any.pt (fun μ => ((σ * e0 μ : ℝ) : ℂ) * I) z x ∈ tubeP (k + 1) :=
    Any.pt_mem (by simp [PointK.Cone, n0, ns, hσ, pow_pos hσ 2]) hz x
  have q := hM (k + 1) V1 _ m
  rw [clor_pt] at q
  show push B h (lorentz B x) * ⟪u, (A (k + 1) _ (Any.pt _ (clor B z) (lorentz B x)) : T.H)⟫_ℂ = h x * ⟪_, (A (k + 1) V1 (Any.pt _ z x) : T.H)⟫_ℂ
  rw [push_apply, inv_left, ← inner_lor, q]

/-- From a total set of smooth vectors to all smooth vectors. -/
theorem on_smooth (hT : Core T) (D : Set T.H) (sD : ∀ v ∈ D, v ∈ T.U.smooth) (dD : Dense (Submodule.span ℂ D : Set T.H)) (V V' : T.L) (h h' : Test)
    (H : ∀ v (hv : v ∈ D), T.U.lor B (T.field V h ⟨v, sD v hv⟩) = (T.field V' h' ⟨T.U.lor B v, PoincareRep.lor_mem (sD v hv) B⟩ : T.H))
    (v : T.U.smooth) : T.U.lor B (T.field V h v) = (T.field V' h' ⟨T.U.lor B v, PoincareRep.lor_mem v.2 B⟩ : T.H) := by
  have dS : Dense (T.U.smooth : Set T.H) := dD.mono (Submodule.span_le.mpr sD)
  refine dS.eq_of_inner_right (𝕜 := ℂ) fun ⟨w, hw⟩ => ?_
  show ⟪w, _⟫_ℂ = ⟪w, _⟫_ℂ
  let w' : T.U.smooth := ⟨T.U.lor B⁻¹ w, PoincareRep.lor_mem hw B⁻¹⟩
  -- both sides are continuous in `v`
  have l (v : T.U.smooth) : ⟪w, T.U.lor B (T.field V h v)⟫_ℂ = ⟪(T.field (T.star V) (bar h) w' : T.H), (v : T.H)⟫_ℂ := by
    rw [inner_lor]; exact hT.laws.field_star V h _ (bar_apply h) v w'
  have r (v : T.U.smooth) : ⟪w, (T.field V' h' ⟨T.U.lor B v, PoincareRep.lor_mem v.2 B⟩ : T.H)⟫_ℂ =
      ⟪T.U.lor B⁻¹ (T.field (T.star V') (bar h') ⟨w, hw⟩), (v : T.H)⟫_ℂ := by
    rw [← inner_lor]; exact hT.laws.field_star V' h' _ (bar_apply h') _ ⟨w, hw⟩
  rw [l, r]
  congr 1
  refine dD.eq_of_inner_left (𝕜 := ℂ) fun ⟨x, hx⟩ => ?_
  show ⟪_, x⟫_ℂ = ⟪_, x⟫_ℂ
  induction hx using Submodule.span_induction with
  | mem x hx => have := H x hx; rw [← l ⟨x, sD x hx⟩, ← r ⟨x, sD x hx⟩]; exact congrArg _ this
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right, inner_add_right, ha, hb]
  | smul c a _ ha => rw [inner_smul_right, inner_smul_right, ha]

end

end Recon.LorField

namespace Recon
open LorField

/-- **The node `FieldMoves`**, from `TubeLorentz`. -/
theorem fieldMoves (hL : TubeLorentz) : FieldMoves := by
  intro T hT κ hκ A hA dA B B' _ hM V h h' e v
  obtain rfl := push_eq e
  have sD : ∀ v ∈ {v : T.H | ∃ k V, ∃ z ∈ tubeP k, v = A k V z}, v ∈ T.U.smooth := by
    rintro _ ⟨k, W, z, -, rfl⟩; exact (A k W z).2
  obtain ⟨u, hu, cu⟩ := exists_cut h
  have a (t : ℝ) (ht : 0 < t) := on_smooth (B := B) hT _ sD dA V (T.rot (B, B') V) (u t) (push B (u t)) (by
    rintro _ ⟨k, W, z, hz, rfl⟩
    exact on_points hL hT hκ hA hM V (cu t ht).1 W hz) v
  have l := ((T.U.lor B).continuous.tendsto _).comp (field_lim hT.laws V hu v)
  have r := field_lim hT.laws (T.rot (B, B') V) (((push B).continuous.tendsto h).comp hu) ⟨T.U.lor B v, PoincareRep.lor_mem v.2 B⟩
  refine tendsto_nhds_unique l (r.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (a t ht).symm

example (hL : TubeLorentz) : FieldMoves := fieldMoves hL

end Recon
