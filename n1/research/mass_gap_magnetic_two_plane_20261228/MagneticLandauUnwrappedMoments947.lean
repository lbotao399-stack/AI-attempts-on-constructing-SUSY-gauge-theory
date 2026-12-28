import XuGap.MagneticLandauResidue947
import XuGap.MagneticLandauFourier947
namespace XuGap.MagneticLandauUnwrappedMoments947
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open XuGap.MagneticLandauResidue947 XuGap.MagneticLandauFourier947

/-- ENNReal Parseval of the exact unit Haar Fourier coefficients, with
summability justified by their actual Hilbert basis. -/
theorem magnetic_parseval_ENN (f : C(UnitAddCircle,ℂ)) :
    ∑' k:ℤ, ENNReal.ofReal (‖fourierCoeff f k‖^2) =
      ENNReal.ofReal (∫ y : UnitAddCircle, ‖f y‖^2 ∂AddCircle.haarAddCircle) := by
  rw [←unit_fourier_parseval]
  apply (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) _).symm
  let g := ContinuousMap.toLp (E:=ℂ) 2 AddCircle.haarAddCircle ℂ f
  have h := (lp.memℓp (fourierBasis.repr g)).summable (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal)
  simpa only [fourierBasis_repr,fourierCoeff_toLp,ENNReal.toReal_ofNat,Real.rpow_two,g] using h

/-- Integrated actual Parseval, with x in its half-open unit interval.
Continuity of every coefficient is supplied by the true x-derivative
theorem or by compact parameter integration. -/
theorem magnetic_integrated_norm_finite
    (u : ℝ→UnitAddCircle→ℂ)
    (hu : Continuous (fun z : ℝ×UnitAddCircle => u z.1 z.2))
    (hc : ∀ k:ℤ, Continuous (magneticCoeff u k)) :
    (∑' k:ℤ, ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u k x‖^2)) < ⊤ := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_univ : IsCompact (univ : Set UnitAddCircle))).exists_bound_of_continuousOn hu.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC (0,0) ⟨⟨by norm_num,by norm_num⟩,mem_univ _⟩)
  rw [←lintegral_tsum (fun k => ((hc k).norm.pow 2).measurable.ennreal_ofReal.aemeasurable)]
  have hsum : ∀ x∈Ico (0:ℝ) 1,
      ∑' k:ℤ, ENNReal.ofReal (‖magneticCoeff u k x‖^2) ≤ ENNReal.ofReal (C^2) := by
    intro x hx
    let v : C(UnitAddCircle,ℂ) := ⟨u x, hu.comp (continuous_const.prodMk continuous_id)⟩
    change ∑' k:ℤ, ENNReal.ofReal (‖fourierCoeff v k‖^2) ≤ _
    rw [magnetic_parseval_ENN]
    apply ENNReal.ofReal_le_ofReal
    have hi : Integrable (fun y:UnitAddCircle => ‖v y‖^2) AddCircle.haarAddCircle :=
      (v.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : ∫ y:UnitAddCircle, (C^2:ℝ) ∂AddCircle.haarAddCircle = C^2 := by simp
    rw [←he]
    apply integral_mono hi (integrable_const _)
    intro y
    have hy := hC (x,y) ⟨⟨hx.1,hx.2.le⟩,mem_univ _⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  calc
    _ ≤ ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (C^2) :=
      lintegral_mono_ae (by filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx; exact hsum x hx)
    _ < ⊤ := by simp


theorem magnetic_residue_interval
    (m:ℕ) (u:ℝ→UnitAddCircle→ℂ)
    (hc:∀ k:ℤ, Continuous (magneticCoeff u k))
    (hseam:∀ x y, u (x+1) y=fourier (m:ℤ) y*u x y)
    (r:Fin m) (n:ℤ) :
    (∫⁻ t in Ico (n:ℝ) (n+1), ENNReal.ofReal (‖magneticCoeff u (r.val:ℤ) t‖^2)) =
      ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u (modeIndex m (r,n)) x‖^2) := by
  have hpre : (fun x : ℝ => x+(n:ℝ)) ⁻¹' Ico (n:ℝ) (n+1) = Ico (0:ℝ) 1 := by
    ext x
    simp only [mem_preimage,mem_Ico]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hp := (measurePreserving_add_right (volume : Measure ℝ) (n:ℝ)).restrict_preimage
    (s := Ico (n:ℝ) (n+1)) measurableSet_Ico
  rw [hpre] at hp
  rw [←hp.lintegral_comp (((hc (r.val:ℤ)).norm.pow 2).measurable.ennreal_ofReal)]
  apply setLIntegral_congr_fun measurableSet_Ico
  exact ae_of_all _ (fun x hx => by
    have h := magnetic_translate_value (m:ℤ) (r.val:ℤ) n (magneticCoeff u)
      (magnetic_fourier_transition u (m:ℤ) hseam) (x+(n:ℝ))
    have hh : x+(n:ℝ)-(n:ℝ)=x := by ring
    rw [hh] at h
    change ENNReal.ofReal (‖magneticCoeff u (r.val:ℤ) (x+(n:ℝ))‖^2) =
      ENNReal.ofReal (‖magneticCoeff u ((r.val:ℤ)-(m:ℤ)*n) x‖^2)
    rw [h])

theorem magnetic_residue_L2 (m:ℕ) (hm:0 < m)
    (u : ℝ→UnitAddCircle→ℂ)
    (hu : Continuous (fun z : ℝ×UnitAddCircle => u z.1 z.2))
    (hc : ∀ k:ℤ, Continuous (magneticCoeff u k))
    (hseam : ∀ x y, u (x+1) y = fourier (m:ℤ) y*u x y)
    (r:Fin m) :
    Integrable (fun t:ℝ => ‖magneticCoeff u (r.val:ℤ) t‖^2) := by
  have hs : (∑' j:Fin m, ∫⁻ t, ENNReal.ofReal (‖magneticCoeff u (j.val:ℤ) t‖^2)) =
      ∑' k:ℤ, ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u k x‖^2) := by
    simp_rw [lintegral_integer_intervals (fun t => ENNReal.ofReal (‖magneticCoeff u _ t‖^2)),
      magnetic_residue_interval m u hc hseam]
    calc
      _ = ∑' p:Fin m×ℤ, ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u (modeIndex m p) x‖^2) :=
        (ENNReal.tsum_prod' (f:=fun p:Fin m×ℤ => ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u (modeIndex m p) x‖^2))).symm
      _ = _ := Equiv.tsum_eq (modeEquiv m hm) (fun k => ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u k x‖^2))
  have h : (∫⁻ t, ENNReal.ofReal (‖magneticCoeff u (r.val:ℤ) t‖^2)) < ⊤ :=
    lt_of_le_of_lt (ENNReal.le_tsum r) (hs.symm ▸ magnetic_integrated_norm_finite u hu hc)
  refine ⟨((hc _).norm.pow 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖magneticCoeff u (r.val:ℤ) _‖)]
  exact h

end
end XuGap.MagneticLandauUnwrappedMoments947
#print axioms XuGap.MagneticLandauUnwrappedMoments947.magnetic_parseval_ENN
#print axioms XuGap.MagneticLandauUnwrappedMoments947.magnetic_integrated_norm_finite
#print axioms XuGap.MagneticLandauUnwrappedMoments947.magnetic_residue_interval
#print axioms XuGap.MagneticLandauUnwrappedMoments947.magnetic_residue_L2
