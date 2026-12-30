import ContactTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Products §4 (8): Taylor remainder at the full-coincidence physical
centre. This uses the segment mean value theorem in the pinned Mathlib
cache, not an unbuilt integral Taylor dependency. The derivative of a
reverse Taylor sum telescopes, leaving only the highest derivative. -/
open Filter Set
open scoped Topology BigOperators ContDiff SchwartzMap
noncomputable section
namespace Step16Contact

variable {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor coefficient for reversing the base point towards the endpoint. -/
def reverseCoeff (n : ℕ) (t : ℝ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * (1-t)^n

theorem hasDerivAt_reverseCoeff_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (reverseCoeff (n+1)) (- reverseCoeff n t) t := by
  unfold reverseCoeff
  have h := (((hasDerivAt_id t).const_sub 1).pow (n+1)).const_mul
    (((n+1).factorial : ℝ)⁻¹)
  refine h.congr_deriv ?_
  simp only [id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have ha : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hb : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- The derivative of the j-th directional jet along the line is the
(j+1)-th jet. This is proved by the chain rule using only cached modules. -/
theorem hasDerivAt_line_jet (f : Y → E) (z h : Y) (j : ℕ) (t : ℝ)
    (hf : ContDiffAt ℝ (j+1) f (z+t • h)) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (z+s • h) (fun _ => h))
      (iteratedFDeriv ℝ (j+1) f (z+t • h) (fun _ => h)) t := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (z+t • h) :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
  have hline : HasDerivAt (fun u : ℝ => z+u • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add z
  have hh := (hdiff.continuousMultilinear_apply_const (fun _ => h)).hasFDerivAt.comp_hasDerivAt
    t hline
  apply hh.congr_deriv
  exact (hdiff.iteratedFDeriv_succ_apply_left' (m := fun _ => h)).symm

/-- Reverse the base point, keeping the target y=z+h fixed. -/
def reverseTaylor (f : Y → E) (z h : Y) (w : ℕ) (t : ℝ) : E :=
  ∑ n ∈ Finset.range (w+1), reverseCoeff n t •
    iteratedFDeriv ℝ n f (z+t • h) (fun _ => h)

/-- The derivative of the reverse Taylor polynomial consists only
of its final uncompensated term. No integral remainder hypothesis. -/
theorem hasDerivAt_reverseTaylor (f : Y → E) (z h : Y) (w : ℕ) (t : ℝ)
    (hf : ContDiffAt ℝ (w+1) f (z+t • h)) :
    HasDerivAt (reverseTaylor f z h w)
      (reverseCoeff w t • iteratedFDeriv ℝ (w+1) f (z+t • h) (fun _ => h)) t := by
  induction w with
  | zero =>
      have he : reverseTaylor f z h 0 = fun s => f (z+s • h) := by
        funext s
        simp [reverseTaylor, reverseCoeff]
      rw [he]
      simpa [reverseCoeff] using hasDerivAt_line_jet f z h 0 t hf
  | succ w ih =>
      have hprev : ContDiffAt ℝ (w+1) f (z+t • h) :=
        hf.of_le (by exact_mod_cast Nat.le_succ (w+1))
      have h1 := ih hprev
      have h2 := (hasDerivAt_reverseCoeff_succ w t).smul
        (hasDerivAt_line_jet f z h (w+1) t hf)
      have he : reverseTaylor f z h (w+1) =
          fun s => reverseTaylor f z h w s +
              reverseCoeff (w+1) s • iteratedFDeriv ℝ (w+1) f (z+s • h) (fun _ => h) := by
        funext s
        unfold reverseTaylor
        rw [Finset.sum_range_succ]
      rw [he]
      apply (h1.add h2).congr_deriv
      rw [neg_smul]
      abel

theorem reverseTaylor_at_one (f : Y → E) (z h : Y) (w : ℕ) :
    reverseTaylor f z h w 1 = f (z+h) := by
  unfold reverseTaylor reverseCoeff
  rw [Finset.sum_eq_single 0]
  · simp [iteratedFDeriv_zero_apply]
  · intro i hi hne
    simp [zero_pow hne]
  · simp

theorem reverseTaylor_at_zero (f : Y → E) (z h : Y) (w : ℕ) :
    reverseTaylor f z h w 0 =
      ∑ n ∈ Finset.range (w+1), (n.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ n f z (fun _ => h) := by
  simp [reverseTaylor, reverseCoeff]

/-- True direct Taylor remainder on a segment for real-normed source and
target spaces. The weaker factorial w! (rather than (w+1)!) is sufficient
for Products §4. The derivative bound is needed only on the segment. -/
theorem segmentTaylor_remainder (f : Y → E) (z h : Y) (w : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hsmooth : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ (w+1) f (z+t • h))
    (hjet : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (w+1) f (z+t • h)‖ ≤ B) :
    ‖f (z+h) - (∑ n ∈ Finset.range (w+1), (n.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ n f z (fun _ => h))‖ ≤
      (w.factorial : ℝ)⁻¹ * B * ‖h‖^(w+1) := by
  let F' (t : ℝ) := reverseCoeff w t • iteratedFDeriv ℝ (w+1) f (z+t • h) (fun _ => h)
  have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt (reverseTaylor f z h w)
      (F' t) (Set.Icc 0 1) t :=
    fun t ht => (hasDerivAt_reverseTaylor f z h w t (hsmooth t ht)).hasDerivWithinAt
  have hderivNorm : ∀ t ∈ Set.Ico (0:ℝ) 1,
      ‖F' t‖ ≤ (w.factorial : ℝ)⁻¹ * B * ‖h‖^(w+1) := by
    intro t ht
    have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
    have ht1 : 1-t ≤ 1 := by linarith [ht.1]
    have hcoef : ‖reverseCoeff w t‖ ≤ (w.factorial : ℝ)⁻¹ := by
      rw [reverseCoeff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_right (by positivity)
      exact pow_le_one₀ ht0 ht1
    have hdelta := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ (w+1) f (z+t • h)) (fun _ => h)
    have hdelta' : ‖iteratedFDeriv ℝ (w+1) f (z+t • h) (fun _ => h)‖ ≤
        B*‖h‖^(w+1) := by
      simpa using hdelta.trans (mul_le_mul_of_nonneg_right
        (hjet t ⟨ht.1, ht.2.le⟩) (by positivity))
    unfold F'
    rw [norm_smul]
    exact (mul_le_mul hcoef hdelta' (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hderivNorm 1
    (by simp)
  simpa [reverseTaylor_at_one, reverseTaylor_at_zero] using h

/-- Same pointwise estimate with a chosen upper bound R for the cover
radius. No uniform-in-cutoff claim follows without the physical radius
and uniform jet hypotheses. -/
theorem jointTaylor_remainder_radius {k : ℕ} (w : ℕ) (z : Y)
    (f : (Fin k → Y) → ℂ) (y : Fin k → Y) (B R : ℝ)
    (hB : 0 ≤ B) (hR : ‖y-diagonal z‖ ≤ R)
    (hsmooth : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ContDiffAt ℝ (w+1) f (diagonal z+t • (y-diagonal z)))
    (hjet : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (w+1) f (diagonal z+t • (y-diagonal z))‖ ≤ B) :
    ‖f y - jointTaylor w z f y‖ ≤ (w.factorial : ℝ)⁻¹ * B * R^(w+1) := by
  have hh := segmentTaylor_remainder f (diagonal z) (y-diagonal z) w B hB hsmooth hjet
  have hEq : diagonal (k:=k) z + (y-diagonal z) = y := by abel
  rw [hEq] at hh
  unfold jointTaylor
  have hs : (∑ n ∈ Finset.range (w+1), (n.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ n f (diagonal z) (fun _ => y-diagonal z)) =
      ∑ n ∈ Finset.range (w+1), (n.factorial : ℂ)⁻¹ *
      iteratedFDeriv ℝ n f (diagonal z) (fun _ => y-diagonal z) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))

/-- Prepend n displacement directions to p fixed readout directions.
Use p+n as dependent arity so Fin.cons is definitional at successors. -/
def prependReadout {p : ℕ} (h : Y) (v : Fin p → Y) :
    (n : ℕ) → (Fin (p+n) → Y)
  | 0 => v
  | n+1 => Fin.cons h (prependReadout h v n)

theorem prod_norm_prependReadout {p : ℕ} (h : Y) (v : Fin p → Y) (n : ℕ) :
    (∏ i, ‖prependReadout h v n i‖) = ‖h‖^n * ∏ i, ‖v i‖ := by
  induction n with
  | zero => simp [prependReadout]
  | succ n ih =>
      change (∏ i : Fin ((p+n)+1), ‖Fin.cons (α := fun _ : Fin ((p+n)+1) => Y) h (prependReadout h v n) i‖) = _
      rw [Fin.prod_univ_succ, pow_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [ih]
      ring

/-- Exact line derivative of an already differentiated readout in
fixed, ordered directions. No symmetry or commuting of directions is
used; new directional jets prepend their displacement direction. -/
theorem hasDerivAt_line_readout {p : ℕ} (f : Y → E) (z h : Y)
    (v : Fin p → Y) (n : ℕ) (t : ℝ)
    (hf : ContDiffAt ℝ (p+n+1) f (z+t • h)) :
    HasDerivAt (fun s : ℝ =>
      iteratedFDeriv ℝ (p+n) f (z+s • h) (prependReadout h v n))
      (iteratedFDeriv ℝ (p+n+1) f (z+t • h) (prependReadout h v (n+1))) t := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (p+n) f) (z+t • h) :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (p+n))
  have hline : HasDerivAt (fun u : ℝ => z+u • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add z
  have hh := (hdiff.continuousMultilinear_apply_const (prependReadout h v n)).hasFDerivAt.comp_hasDerivAt
    t hline
  apply hh.congr_deriv
  rw [hdiff.iteratedFDeriv_succ_apply_left']
  simp [prependReadout, Fin.tail_def]

/-- Reverse Taylor series of the pre-differentiated readout. -/
def reverseReadoutTaylor {p : ℕ} (f : Y → E) (z h : Y) (v : Fin p → Y)
    (w : ℕ) (t : ℝ) : E :=
  ∑ n ∈ Finset.range (w+1), reverseCoeff n t •
    iteratedFDeriv ℝ (p+n) f (z+t • h) (prependReadout h v n)

theorem hasDerivAt_reverseReadoutTaylor {p : ℕ} (f : Y → E)
    (z h : Y) (v : Fin p → Y) (w : ℕ) (t : ℝ)
    (hf : ContDiffAt ℝ (p+w+1) f (z+t • h)) :
    HasDerivAt (reverseReadoutTaylor f z h v w)
      (reverseCoeff w t • iteratedFDeriv ℝ (p+w+1) f (z+t • h)
        (prependReadout h v (w+1))) t := by
  induction w with
  | zero =>
      have he : reverseReadoutTaylor f z h v 0 = fun s =>
          iteratedFDeriv ℝ p f (z+s • h) v := by
        funext s
        simp [reverseReadoutTaylor, reverseCoeff, prependReadout]
      rw [he]
      simpa [reverseCoeff, prependReadout] using hasDerivAt_line_readout f z h v 0 t hf
  | succ w ih =>
      have hprev : ContDiffAt ℝ (p+w+1) f (z+t • h) :=
        hf.of_le (by exact_mod_cast Nat.le_succ (p+w+1))
      have h1 := ih hprev
      have h2 := (hasDerivAt_reverseCoeff_succ w t).smul
        (hasDerivAt_line_readout f z h v (w+1) t hf)
      have he : reverseReadoutTaylor f z h v (w+1) =
          fun s => reverseReadoutTaylor f z h v w s +
              reverseCoeff (w+1) s • iteratedFDeriv ℝ (p+(w+1)) f (z+s • h)
                (prependReadout h v (w+1)) := by
        funext s
        unfold reverseReadoutTaylor
        rw [Finset.sum_range_succ]
      rw [he]
      apply (h1.add h2).congr_deriv
      have hd : iteratedFDeriv ℝ (p+w+1) f (z+t • h) (prependReadout h v (w+1)) =
          iteratedFDeriv ℝ (p+(w+1)) f (z+t • h) (prependReadout h v (w+1)) := rfl
      rw [hd, neg_smul]
      abel

theorem reverseReadoutTaylor_at_one {p : ℕ} (f : Y → E)
    (z h : Y) (v : Fin p → Y) (w : ℕ) :
    reverseReadoutTaylor f z h v w 1 = iteratedFDeriv ℝ p f (z+h) v := by
  unfold reverseReadoutTaylor reverseCoeff
  rw [Finset.sum_eq_single 0]
  · simp [prependReadout]
  · intro i hi hne
    simp [zero_pow hne]
  · simp

theorem reverseReadoutTaylor_at_zero {p : ℕ} (f : Y → E)
    (z h : Y) (v : Fin p → Y) (w : ℕ) :
    reverseReadoutTaylor f z h v w 0 =
      ∑ n ∈ Finset.range (w+1), (n.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (p+n) f z (prependReadout h v n) := by
  simp [reverseReadoutTaylor, reverseCoeff]

/-- The Taylor remainder for an ordered p-th derivative readout,
through p+w total derivative order, with uniform total jet bound B.
This is a theorem about Taylor expansion of the already differentiated
readout. Identifying it with differentiation of the ORIGINAL scalar
Taylor polynomial requires the separate smooth mixed-derivative
coherence identity; that step is not assumed implicitly here. -/
theorem segmentReadout_remainder {p : ℕ} (f : Y → E) (z h : Y)
    (v : Fin p → Y) (w : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hsmooth : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ (p+w+1) f (z+t • h))
    (hjet : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (p+w+1) f (z+t • h)‖ ≤ B) :
    ‖iteratedFDeriv ℝ p f (z+h) v -
      (∑ n ∈ Finset.range (w+1), (n.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (p+n) f z (prependReadout h v n))‖ ≤
      (w.factorial : ℝ)⁻¹ * B * (‖h‖^(w+1) * ∏ j, ‖v j‖) := by
  let F' (t : ℝ) := reverseCoeff w t • iteratedFDeriv ℝ (p+w+1) f (z+t • h)
    (prependReadout h v (w+1))
  have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1,
      HasDerivWithinAt (reverseReadoutTaylor f z h v w)
        (F' t) (Set.Icc 0 1) t :=
    fun t ht => (hasDerivAt_reverseReadoutTaylor f z h v w t (hsmooth t ht)).hasDerivWithinAt
  have hderivNorm : ∀ t ∈ Set.Ico (0:ℝ) 1,
      ‖F' t‖ ≤ (w.factorial : ℝ)⁻¹ * B * (‖h‖^(w+1) * ∏ j, ‖v j‖) := by
    intro t ht
    have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
    have ht1 : 1-t ≤ 1 := by linarith [ht.1]
    have hcoef : ‖reverseCoeff w t‖ ≤ (w.factorial : ℝ)⁻¹ := by
      rw [reverseCoeff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_right (by positivity)
      exact pow_le_one₀ ht0 ht1
    have hdelta := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ (p+w+1) f (z+t • h)) (prependReadout h v (w+1))
    have hdelta' : ‖iteratedFDeriv ℝ (p+w+1) f (z+t • h) (prependReadout h v (w+1))‖ ≤
        B * (‖h‖^(w+1) * ∏ j, ‖v j‖) := by
      calc
        _ ≤ B * ∏ j, ‖prependReadout h v (w+1) j‖ := hdelta.trans
          (mul_le_mul_of_nonneg_right (hjet t ⟨ht.1, ht.2.le⟩) (by positivity))
        _ = _ := congrArg (fun K : ℝ => B*K) (prod_norm_prependReadout h v (w+1))
    unfold F'
    rw [norm_smul]
    exact (mul_le_mul hcoef hdelta' (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hderivNorm 1 (by simp)
  simpa [reverseReadoutTaylor_at_one, reverseReadoutTaylor_at_zero] using h

/-- Same source-weighted gain for any p readout derivatives in unit
directions, with p+w remaining total order. Multiplying by rho^p
pays the readout degree when rho ≤ the cover radius R. -/
theorem segmentReadout_weighted_remainder {p : ℕ} (f : Y → E) (z h : Y)
    (v : Fin p → Y) (w : ℕ) (B ρ R : ℝ)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) (hhR : ‖h‖ ≤ R)
    (hv : ∏ j, ‖v j‖ ≤ 1)
    (hsmooth : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ (p+w+1) f (z+t • h))
    (hjet : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (p+w+1) f (z+t • h)‖ ≤ B) :
    ρ^p * ‖iteratedFDeriv ℝ p f (z+h) v -
      (∑ n ∈ Finset.range (w+1), (n.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (p+n) f z (prependReadout h v n))‖ ≤
      B * R^(p+w+1) := by
  have hfac : (w.factorial : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.factorial_pos w
  have hR : 0 ≤ R := hρ.trans hρR
  have hProd : 0 ≤ ∏ j, ‖v j‖ := by positivity
  calc
    _ ≤ ρ^p * ((w.factorial : ℝ)⁻¹ * B * (‖h‖^(w+1) * ∏ j, ‖v j‖)) :=
      mul_le_mul_of_nonneg_left (segmentReadout_remainder f z h v w B hB hsmooth hjet)
        (pow_nonneg hρ p)
    _ ≤ ρ^p * (1 * B * (‖h‖^(w+1) * 1)) := by gcongr
    _ ≤ R^p * (1 * B * (R^(w+1) * 1)) := by gcongr
    _ = _ := by rw [show p+w+1=p+(w+1) by omega, pow_add]; ring

/-- For Products (8), total Taylor order w and readout order p≤w.
Given the explicit polynomial coherence identity for this readout,
the derivative remainder in unit directions obeys exactly the same
cover exponent, after the physical derivative weighting rho^p.
The coherence premise still needs proof for general smooth joint tests;
we do not assert that it follows from pointwise Taylor remainder. -/
theorem jointTaylor_readout_weighted_of_coherence {k p : ℕ} (w : ℕ)
    (hp : p ≤ w) (z : Y) (f : (Fin k → Y) → ℂ)
    (y : Fin k → Y) (v : Fin p → (Fin k → Y)) (B ρ R : ℝ)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R)
    (hyR : ‖y - diagonal z‖ ≤ R) (hv : ∏ j, ‖v j‖ ≤ 1)
    (hsmooth : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ContDiffAt ℝ (w+1) f (diagonal z+t • (y-diagonal z)))
    (hjet : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (p+(w-p)+1) f (diagonal z+t • (y-diagonal z))‖ ≤ B)
    (hcoherence : iteratedFDeriv ℝ p (jointTaylor w z f) y v =
      ∑ n ∈ Finset.range (w-p+1), (n.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (p+n) f (diagonal z) (prependReadout (y-diagonal z) v n)) :
    ρ^p * ‖iteratedFDeriv ℝ p f y v - iteratedFDeriv ℝ p (jointTaylor w z f) y v‖ ≤
      B * R^(w+1) := by
  have hs : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ContDiffAt ℝ ((p : WithTop ℕ∞)+(↑(w-p) : WithTop ℕ∞)+1) f (diagonal z+t • (y-diagonal z)) := by
    intro t ht
    have he : (p : WithTop ℕ∞) + (↑(w-p) : WithTop ℕ∞) + 1 = (↑w : WithTop ℕ∞) + 1 :=
      by exact_mod_cast (show p+(w-p)+1=w+1 by omega)
    rw [he]
    exact hsmooth t ht
  have hh := segmentReadout_weighted_remainder f (diagonal z) (y-diagonal z) v (w-p)
    B ρ R hB hρ hρR hyR hv hs hjet
  have hEq : diagonal (k:=k) z + (y-diagonal z) = y := by abel
  rw [hEq, ← hcoherence, show p+(w-p)+1=w+1 by omega] at hh
  exact hh

/-- Exact short-lift cover radius form: a joint Schwartz profile
provides a uniform (0,w+1) seminorm, and the supplied physical cover
geometry gives the radius factor (1+n)*rho. -/
theorem jointTaylor_schwartz_cover {k : ℕ} (w n : ℕ) (z : Y)
    (f : 𝓢(Fin k → Y, ℂ)) (y : Fin k → Y) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hcover : ‖y-diagonal z‖ ≤ (1+(n : ℝ))*ρ) :
    ‖f y - jointTaylor w z (f : (Fin k → Y) → ℂ) y‖ ≤
      (SchwartzMap.seminorm ℂ 0 (w+1) f) * ((1+(n : ℝ))*ρ)^(w+1) := by
  let B := SchwartzMap.seminorm ℂ 0 (w+1) f
  have hB : 0 ≤ B := apply_nonneg _ _
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ContDiffAt ℝ (w+1) (f : (Fin k → Y) → ℂ) (diagonal z+t • (y-diagonal z)) :=
    (f.smooth (↑(w+1) : ℕ∞)).contDiffAt
  have hh (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (w+1) (f : (Fin k → Y) → ℂ)
        (diagonal z+t • (y-diagonal z))‖ ≤ B :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f (w+1) _
  have hfac : (w.factorial : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.factorial_pos w
  calc
    _ ≤ (w.factorial : ℝ)⁻¹ * B * ((1+(n : ℝ))*ρ)^(w+1) :=
      jointTaylor_remainder_radius w z (f : (Fin k → Y) → ℂ) y B
        ((1+(n : ℝ))*ρ) hB hcover hs hh
    _ ≤ 1 * B * ((1+(n : ℝ))*ρ)^(w+1) := by gcongr
    _ = _ := by simp [B]

#print axioms hasDerivAt_reverseTaylor
#print axioms segmentTaylor_remainder
#print axioms jointTaylor_remainder_radius
#print axioms hasDerivAt_line_readout
#print axioms segmentReadout_remainder
#print axioms segmentReadout_weighted_remainder
#print axioms jointTaylor_readout_weighted_of_coherence
#print axioms jointTaylor_schwartz_cover
end Step16Contact
