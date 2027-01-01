import OddSplit
import Recon.Proof.HalfSpectrum

/-! # The node `ConeOfHalf`

A momentum off the forward cone has negative energy in some Lorentz frame. So a symbol supported near it gives zero, and a finite partition
covers compact supports. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate

open MeasureTheory Filter Complex GoT GoT.Theory GoT.PoincareRep

namespace Recon.Frame

theorem lorE_apply (A : SL2) (x : E4) : Lorentz.lorE A x = lorentz A x := rfl

/-- Change of variables in an integral over space-time. -/
theorem integral_lin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E4 ≃L[ℝ] E4) :
    ∃ J : ℝ, J ≠ 0 ∧ ∀ G : E4 → F, ∫ x, G (e x) = J • ∫ x, G x := by
  have d : LinearMap.det (e.toLinearEquiv : E4 →ₗ[ℝ] E4) ≠ 0 := e.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨|(LinearMap.det (e.toLinearEquiv : E4 →ₗ[ℝ] E4))⁻¹|, by simpa using d, fun G => ?_⟩
  have m := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E4) d
  have := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integral_map (μ := volume) G
  change ∫ x, G (e x) = _
  refine this.symm.trans ?_
  change ∫ x, G x ∂(Measure.map (e.toLinearEquiv : E4 →ₗ[ℝ] E4) volume) = _
  rw [m, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The energy after the map of the triangular matrix with the rows `(k, x + iy)`, `(0, 1/k)` -/
theorem energy (p : E4) {k : ℝ} (hk : 0 < k) (x y : ℝ) : ∃ A : SL2, 2 * lorentz A p 0 =
    k ^ 2 * (p 0 + p 3) + 2 * k * (x * p 1 - y * p 2) + (x ^ 2 + y ^ 2 + 1 / k ^ 2) * (p 0 - p 3) := by
  obtain ⟨a, b, c, e⟩ := Lorentz.mink_entries p
  have kc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨⟨!![(k : ℂ), ⟨x, y⟩; 0, (k : ℂ)⁻¹], by simp [Matrix.det_fin_two, kc]⟩, ?_⟩
  refine (congrArg re (Lorentz.lorentz_time _ p)).trans ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, a, b, c, e]
  simp [-ofReal_add, -ofReal_sub, ← ofReal_inv]
  field_simp
  ring

/-- Off the cone some frame has negative energy. -/
theorem exists_frame {p : E4} (h : p ∉ forwardCone) : ∃ A : SL2, lorentz A p 0 < 0 := by
  by_cases h0 : 0 ≤ p 0
  swap
  · exact ⟨1, by rw [Lorentz.lorentz_one]; exact not_le.mp h0⟩
  have sq : spaceSq p = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by simp [spaceSq, Fin.sum_univ_three]
  have d : p 0 ^ 2 < p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by rw [← sq]; exact not_le.mp fun g => h ⟨h0, g⟩
  set a := p 0 + p 3 with ha
  set b := p 0 - p 3 with hb
  set c := p 1 ^ 2 + p 2 ^ 2 with hc
  have D : 0 < c - a * b := by rw [ha, hb, hc]; nlinarith
  rcases eq_or_ne b 0 with e | e
  · have c0 : 0 < c := by simpa [e] using D
    obtain ⟨A, hA⟩ := energy p one_pos (-((a + 1) / (2 * c)) * p 1) ((a + 1) / (2 * c) * p 2)
    refine ⟨A, ?_⟩
    rw [← ha, ← hb, e] at hA
    have : (a + 1) / (2 * c) * c = (a + 1) / 2 := by field_simp
    have q : 2 * lorentz A p 0 = a - 2 * ((a + 1) / (2 * c) * c) := by rw [hA, hc]; ring
    linarith
  · obtain ⟨t, t0, ht⟩ : ∃ t > 0, t * ((a * b - c) / b) + 1 / t * b < 0 := by
      rcases lt_or_gt_of_ne e with n | n
      · have b2 : 0 < b ^ 2 := by positivity
        refine ⟨b ^ 2 / (b ^ 2 + (c - a * b)), by positivity, ?_⟩
        have E : 0 < b ^ 2 + (c - a * b) := by positivity
        have : b ^ 2 / (b ^ 2 + (c - a * b)) * ((a * b - c) / b) + 1 / (b ^ 2 / (b ^ 2 + (c - a * b))) * b =
            ((b ^ 2 + (c - a * b)) ^ 2 - b ^ 2 * (c - a * b)) / (b * (b ^ 2 + (c - a * b))) := by field_simp; ring
        rw [this]
        exact div_neg_of_pos_of_neg (by nlinarith) (mul_neg_of_neg_of_pos n E)
      · refine ⟨1 + b ^ 2 / (c - a * b), by positivity, ?_⟩
        have E : 0 < b ^ 2 + (c - a * b) := by positivity
        have : (1 + b ^ 2 / (c - a * b)) * ((a * b - c) / b) + 1 / (1 + b ^ 2 / (c - a * b)) * b =
            (b ^ 2 * (c - a * b) - (b ^ 2 + (c - a * b)) ^ 2) / (b * (b ^ 2 + (c - a * b))) := by
          have he : 1 + b ^ 2 / (c - a * b) = (b ^ 2 + (c - a * b)) / (c - a * b) := by
            rw [add_div, div_self D.ne', add_comm]
          rw [he, ← neg_sub c (a * b), one_div, inv_div]
          set u := c - a * b
          field_simp [D.ne', E.ne']
          ring
        rw [this]
        exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg b]) (by positivity)
    obtain ⟨r, r0, rfl⟩ : ∃ r > 0, t = r ^ 2 := ⟨√t, Real.sqrt_pos.mpr t0, (Real.sq_sqrt t0.le).symm⟩
    obtain ⟨A, hA⟩ := energy p r0 (-r * p 1 / b) (r * p 2 / b)
    refine ⟨A, ?_⟩
    rw [← ha, ← hb] at hA
    have q : 2 * lorentz A p 0 = r ^ 2 * ((a * b - c) / b) + 1 / r ^ 2 * b := by
      rw [hA, hc]
      field_simp
      ring
    linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)

/-- Positive energy, read in the frame `A` -/
theorem frame_zero (h : U.SpectrumIn {p | 0 ≤ p 0}) (A : SL2) (f : Test) (s : tsupport (symbol f) ⊆ {p | lorentz A p 0 < 0}) (v : H) :
    Band.smear U f v = 0 := by
  let g : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Lorentz.lorE A⁻¹) f
  have gA (x : E4) : g x = f (Lorentz.lorE A⁻¹ x) := rfl
  have inv (x : E4) : lorentz A (lorentz A⁻¹ x) = x := by rw [Lorentz.lorentz_mul, mul_inv_cancel, Lorentz.lorentz_one]
  obtain ⟨J, J0, hJ⟩ := integral_lin (F := ℂ) (Lorentz.lorE A⁻¹)
  obtain ⟨K, K0, hK⟩ := integral_lin (F := H) (Lorentz.lorE A⁻¹)
  have t (p : E4) : symbol g p = J • symbol f (Lorentz.lorE A⁻¹ p) := by
    rw [Lorentz.symbol_eq, Lorentz.symbol_eq, ← hJ]
    simp only [gA, lorE_apply, Lorentz.mdot_lorentz]
  have t' : tsupport (symbol g) ⊆ {p | p 0 < 0} := fun p hp => by
    have q : p ∈ Lorentz.lorE A⁻¹ ⁻¹' tsupport (symbol f) := by
      have c := tsupport_comp_eq_preimage (symbol f) (Lorentz.lorE A⁻¹).toHomeomorph
      change tsupport (symbol f ∘ Lorentz.lorE A⁻¹) = Lorentz.lorE A⁻¹ ⁻¹' _ at c
      rw [← c]
      refine closure_mono (show Function.support (symbol g) ⊆ Function.support (symbol f ∘ Lorentz.lorE A⁻¹) from fun x hx hx' => hx ?_) hp
      rw [t, show symbol f (Lorentz.lorE A⁻¹ x) = 0 from hx', smul_zero]
    have := s q
    rwa [Set.mem_setOf_eq, lorE_apply, inv] at this
  have z := h g (Set.disjoint_left.mpr fun p hp (hp' : 0 ≤ p 0) => absurd (t' hp) (not_lt.mpr hp')) (U.lor A v)
  have k := hK fun y => f y • U.trans (lorentz A y) (U.lor A v)
  simp only [lorE_apply, inv, ← U.covariant] at k
  change ∫ x, f (lorentz A⁻¹ x) • U.trans x (U.lor A v) = 0 at z
  rw [z] at k
  have k' := (smul_eq_zero.mp k.symm).resolve_left K0
  have m := (U.lor A).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (U.smear_integrable f v)
  simp only [map_smul] at m
  exact (U.lor A).map_eq_zero_iff.mp ((show U.lor A (∫ x, f x • U.trans x v) = _ from m.symm).trans k')

/-- **The node `ConeOfHalf`.** -/
theorem _root_.Recon.coneOfHalf : ConeOfHalf := by
  intro H _ _ _ U h f hf v
  refine Half.of_compact U (S := forwardCone) (fun f cf d => ?_) f hf
  obtain ⟨_, _, l, b⟩ := OddLocal.glue (fun g => Band.smear U (Band.ofSym g) v = 0)
    (by simpa using congrArg (fun g => Band.smear U g v) (Half.ofSym_smul 0 0) |>.trans (by rw [Band.smear_smul, zero_smul]))
    (fun g k hg hk => by
      rw [SUSYCone.add_inv, Band.smear_add, hg, hk, add_zero]) cf fun p hp => by
      obtain ⟨A, hA⟩ := exists_frame (Set.disjoint_left.mp d hp)
      have c : Continuous fun p : E4 => lorentz A p 0 := by
        have := (Lorentz.lorE A).continuous
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp this
      refine ⟨{p | lorentz A p 0 < 0}, isOpen_lt c continuous_const, hA, fun g _ s => frame_zero U h A _ ?_ v⟩
      rwa [Band.symbol_ofSym]
  exact b f cf l

end Recon.Frame
