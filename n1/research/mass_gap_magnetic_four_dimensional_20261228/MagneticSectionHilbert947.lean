import XuGap.MagneticLandauNormIdentity947
import XuGap.MagneticSmoothResidueGraph947
import XuGap.MagneticGroundFrame947
namespace XuGap.MagneticSectionHilbert947
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace BigOperators
open XuGap.MagneticLandauNormIdentity947 XuGap.MagneticLandauFourier947
open XuGap.MagneticLandauUnwrappedMoments947 XuGap.MagneticSmoothResidueGraph947

abbrev Rect := ℝ×UnitAddCircle
abbrev MagH := Lp ℂ 2 magMeasure
abbrev LineH := Lp ℂ 2 (volume:Measure ℝ)

/-- Actual continuous magnetic cover sections, including the original
unitary transition, form a complex vector submodule. -/
def sectionSpace (m:ℕ) : Submodule ℂ (Rect→ℂ) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x+1,y)=fourier (m:ℤ) y*f (x,y)}
  zero_mem' := by exact ⟨continuous_const,fun x y=>by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1,?_⟩
    intro x y
    simp only [Pi.add_apply,hf.2,hg.2,mul_add]
  smul_mem' := by
    intro c f hf
    refine ⟨continuous_const.mul hf.1,?_⟩
    intro x y
    simp only [Pi.smul_apply,smul_eq_mul,hf.2]
    ring

theorem section_memLp (m:ℕ) (u:sectionSpace m) :
    MemLp u.1 2 magMeasure := by
  let K : Set Rect := Icc (0:ℝ) 1 ×ˢ (univ:Set UnitAddCircle)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn u.2.1.continuousOn
  have hAE : ∀ᵐ z ∂magMeasure,z∈K := by
    unfold magMeasure
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod MeasurableSet.univ)]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact Filter.Eventually.of_forall (fun y=>⟨⟨hx.1,hx.2.le⟩,mem_univ y⟩)
  haveI : IsFiniteMeasure magMeasure := by unfold magMeasure; infer_instance
  exact MemLp.of_bound u.2.1.aestronglyMeasurable C (hAE.mono hC)

def toMag (m:ℕ) (u:sectionSpace m) : MagH := (section_memLp m u).toLp u.1

def residue (m:ℕ) (u:sectionSpace m) (r:Fin m) (t:ℝ) : ℂ :=
  magneticCoeff (fun x y=>u.1 (x,y)) (r.val:ℤ) t

theorem residue_memLp (m:ℕ) (hm:0 < m) (u:sectionSpace m) (r:Fin m) :
    MemLp (residue m u r) 2 volume := by
  have hc := magneticCoeff_continuous (fun x y=>u.1 (x,y)) u.2.1
  exact (memLp_two_iff_integrable_sq_norm (hc _).aestronglyMeasurable).2
    (magnetic_residue_L2 m hm _ u.2.1 hc u.2.2 r)

def toResidue (m:ℕ) (hm:0 < m) (u:sectionSpace m) (r:Fin m) : LineH :=
  (residue_memLp m hm u r).toLp (residue m u r)

theorem lp_norm_sq {X:Type*} [MeasurableSpace X] {μ:Measure X}
    (f:X→ℂ) (hf:MemLp f 2 μ) :
    ‖hf.toLp f‖^2=∫ x,‖f x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- Actual Hilbert norm isometry on continuous magnetic sections, complete
finite residue roster. The earlier nonnegative identity now gives an
ordinary real squared norm equality with all integrability verified. -/
theorem section_norm_isometry (m:ℕ) (hm:0 < m) (u:sectionSpace m) :
    ‖toMag m u‖^2=∑ r:Fin m, ‖toResidue m hm u r‖^2 := by
  have h := residue_joint_norm_identity m hm (fun x y=>u.1 (x,y)) u.2.1
    (magneticCoeff_continuous _ u.2.1) u.2.2
  have hR (r:Fin m) : (∫⁻ t, ENNReal.ofReal (‖residue m u r t‖^2)) =
      ENNReal.ofReal (∫ t, ‖residue m u r t‖^2) :=
    (ofReal_integral_eq_lintegral_ofReal
      ((residue_memLp m hm u r).integrable_norm_pow (by norm_num))
      (Filter.Eventually.of_forall (fun t=>sq_nonneg ‖residue m u r t‖))).symm
  change (∑' r:Fin m, ∫⁻ t, ENNReal.ofReal (‖residue m u r t‖^2)) =
    ∫⁻ z, ENNReal.ofReal (‖u.1 z‖^2) ∂magMeasure at h
  simp_rw [hR] at h
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((section_memLp m u).integrable_norm_pow (by norm_num))
    (Filter.Eventually.of_forall (fun t=>sq_nonneg ‖u.1 t‖))] at h
  rw [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun i _=>integral_nonneg (fun t=>sq_nonneg _))] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>integral_nonneg (fun t=>sq_nonneg _))),
    ENNReal.toReal_ofReal (integral_nonneg (fun t=>sq_nonneg _))] at hreal
  unfold toMag toResidue
  simp_rw [lp_norm_sq]
  exact hreal.symm


theorem residue_add (m:ℕ) (u v:sectionSpace m) (r:Fin m) :
    residue m (u+v) r = residue m u r + residue m v r := by
  funext t
  change fourierCoeff (fun y=>u.1 (t,y)+v.1 (t,y)) (r.val:ℤ)=_
  unfold residue magneticCoeff fourierCoeff
  simp_rw [smul_eq_mul,mul_add]
  have hu : Integrable (fun y:UnitAddCircle=>fourier (-(r.val:ℤ)) y*u.1 (t,y)) AddCircle.haarAddCircle :=
    ((fourier _).continuous.mul u.2.1.curry_right).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun y:UnitAddCircle=>fourier (-(r.val:ℤ)) y*v.1 (t,y)) AddCircle.haarAddCircle :=
    ((fourier _).continuous.mul v.2.1.curry_right).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hu hv]
  rfl

theorem residue_smul (m:ℕ) (c:ℂ) (u:sectionSpace m) (r:Fin m) :
    residue m (c • u) r = c • residue m u r := by
  funext t
  change fourierCoeff (fun y=>c*u.1 (t,y)) (r.val:ℤ)=_
  rw [fourierCoeff.const_mul]
  rfl

def magLinear (m:ℕ) : sectionSpace m→ₗ[ℂ] MagH where
  toFun := toMag m
  map_add' := by
    intro u v
    unfold toMag
    exact MemLp.toLp_add (section_memLp m u) (section_memLp m v)
  map_smul' := by
    intro c u
    unfold toMag
    apply Lp.ext
    filter_upwards [(section_memLp m (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((section_memLp m u).toLp u.1),(section_memLp m u).coeFn_toLp] with x hx hy hz
    simp only [RingHom.id_apply] at *
    rw [hx,hy,Pi.smul_apply,hz]
    rfl

def residueLinear (m:ℕ) (hm:0 < m) (r:Fin m) : sectionSpace m→ₗ[ℂ] LineH where
  toFun := fun u=>toResidue m hm u r
  map_add' := by
    intro u v
    unfold toResidue
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (congrFun (residue_add m u v r))
  map_smul' := by
    intro c u
    unfold toResidue
    apply Lp.ext
    filter_upwards [(residue_memLp m hm (c • u) r).coeFn_toLp,
      Lp.coeFn_smul c ((residue_memLp m hm u r).toLp (residue m u r)),
      (residue_memLp m hm u r).coeFn_toLp] with x hx hy hz
    simp only [RingHom.id_apply] at *
    rw [hx,hy,Pi.smul_apply,hz]
    exact congrFun (residue_smul m c u r) x

def residueTuple (m:ℕ) (hm:0 < m) : sectionSpace m→ₗ[ℂ] PiLp 2 (fun _ : Fin m=>LineH) where
  toFun := fun u => (WithLp.equiv 2 (Fin m→LineH)).symm (fun r => residueLinear m hm r u)
  map_add' := by
    intro u v
    apply PiLp.ext
    intro r
    exact (residueLinear m hm r).map_add u v
  map_smul' := by
    intro c u
    apply PiLp.ext
    intro r
    exact (residueLinear m hm r).map_smul c u

theorem tuple_norm_sq (m:ℕ) (hm:0 < m) (u:sectionSpace m) :
    ‖magLinear m u‖^2=‖residueTuple m hm u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact section_norm_isometry m hm u

/-- The actual row Hilbert inner product is the sum of exact residue
inner products. Polarization is justified by the original physical
norm identity and the proven linear source read, not a model basis. -/
theorem physical_inner_residue (m:ℕ) (hm:0 < m) (u v:sectionSpace m) :
    ⟪magLinear m u,magLinear m v⟫_ℂ =
      ∑ r:Fin m, ⟪residueLinear m hm r u,residueLinear m hm r v⟫_ℂ := by
  have h : ⟪magLinear m u,magLinear m v⟫_ℂ =
      ⟪residueTuple m hm u,residueTuple m hm v⟫_ℂ := by
    rw [inner_eq_sum_norm_sq_div_four,inner_eq_sum_norm_sq_div_four]
    simp_rw [←map_smul,←map_add,←map_sub]
    have hh (w:sectionSpace m) : ‖magLinear m w‖=‖residueTuple m hm w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tuple_norm_sq m hm w)
    simp_rw [hh]
  rw [h,PiLp.inner_apply]
  rfl



open XuGap.MagneticGroundFrame947 XuGap.MagneticLandauFourierSynthesis947

def groundSection (m:ℕ) (hm:0 < m) (r:Fin m) : sectionSpace m :=
  ⟨fun z=>ground m r z.1 z.2,ground_joint_continuous m hm r,ground_seam m hm r⟩

theorem groundSection_residue (m:ℕ) (hm:0 < m) (r q:Fin m) (t:ℝ) :
    residue m (groundSection m hm r) q t =
      Real.exp (-(Real.pi*(m:ℝ))*(t-(q.val:ℝ)/(m:ℝ))^2) •
        (if q=r then (1:ℂ) else 0) := by
  change fourierCoeff (ground m r t) (q.val:ℤ)=_
  rw [ground_coeff m hm,gaussianCoeff,amplitude_residue]
  push_cast
  rfl

theorem groundSection_cross_zero (m:ℕ) (hm:0 < m) {r q:Fin m} (hne:r≠q) :
    ⟪magLinear m (groundSection m hm r),magLinear m (groundSection m hm q)⟫_ℂ=0 := by
  rw [physical_inner_residue m hm]
  apply Finset.sum_eq_zero
  intro j hj
  have zero_line (k:Fin m) (hk:j≠k) :
      residueLinear m hm j (groundSection m hm k)=0 := by
    apply Lp.ext
    have h := (residue_memLp m hm (groundSection m hm k) j).coeFn_toLp
    filter_upwards [h,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:= (volume:Measure ℝ))] with t ht hz
    change (toResidue m hm (groundSection m hm k) j) t=_
    unfold toResidue
    rw [ht,hz,groundSection_residue m hm,if_neg hk,smul_zero]
    rfl
  by_cases hr:j=r
  · have hq:j≠q := by simpa [hr] using hne
    rw [zero_line q hq,inner_zero_right]
  · rw [zero_line r hr,inner_zero_left]

/-- Exact rectangle inner product with the ground row equals its
Gaussian residue overlap (in centered real coordinate). -/
theorem groundSection_inner_overlap (m:ℕ) (hm:0 < m) (r:Fin m) (u:sectionSpace m) :
    ⟪magLinear m (groundSection m hm r),magLinear m u⟫_ℂ =
      ∫ t:ℝ, Real.exp (-(Real.pi*(m:ℝ))*t^2) •
        residue m u r (t+(r.val:ℝ)/(m:ℝ)) := by
  rw [physical_inner_residue m hm]
  classical
  have hz (j:Fin m) (hj:j≠r) :
      ⟪residueLinear m hm j (groundSection m hm r),residueLinear m hm j u⟫_ℂ=0 := by
    rw [L2.inner_def]
    have h0 := (residue_memLp m hm (groundSection m hm r) j).coeFn_toLp
    apply integral_eq_zero_of_ae
    filter_upwards [h0] with t ht
    change ⟪(toResidue m hm (groundSection m hm r) j) t,(toResidue m hm u j) t⟫_ℂ=0
    unfold toResidue at *
    rw [ht,groundSection_residue m hm,if_neg hj,smul_zero,inner_zero_left]
  rw [Finset.sum_eq_single r (fun j _ hj=>hz j hj) (by simp)]
  rw [L2.inner_def]
  have he : (∫ t, ⟪(residueLinear m hm r (groundSection m hm r)) t,
      (residueLinear m hm r u) t⟫_ℂ) =
      ∫ t, Real.exp (-(Real.pi*(m:ℝ))*(t-(r.val:ℝ)/(m:ℝ))^2) • residue m u r t := by
    apply integral_congr_ae
    filter_upwards [(residue_memLp m hm (groundSection m hm r) r).coeFn_toLp,
      (residue_memLp m hm u r).coeFn_toLp] with t ht hu
    change ⟪(toResidue m hm (groundSection m hm r) r) t,(toResidue m hm u r) t⟫_ℂ=_
    unfold toResidue
    rw [ht,hu,groundSection_residue m hm,if_pos rfl,RCLike.inner_apply']
    simp only [Complex.real_smul,mul_one,map_mul,Complex.conj_ofReal]
  rw [he]
  let b := (r.val:ℝ)/(m:ℝ)
  let G := fun t:ℝ=>Real.exp (-(Real.pi*(m:ℝ))*(t-b)^2) • residue m u r t
  have hGc : Continuous G := by
    unfold G b
    apply Continuous.smul
    · fun_prop
    · exact magneticCoeff_continuous _ u.2.1 _
  -- exact shift; rewrite centered Gaussian and old coordinate
  change (∫ t,G t) = _
  rw [←integral_add_right_eq_self G b]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t=>by simp [G,b])


end
end XuGap.MagneticSectionHilbert947
#print axioms XuGap.MagneticSectionHilbert947.section_memLp
#print axioms XuGap.MagneticSectionHilbert947.residue_memLp
#print axioms XuGap.MagneticSectionHilbert947.lp_norm_sq
#print axioms XuGap.MagneticSectionHilbert947.section_norm_isometry

#print axioms XuGap.MagneticSectionHilbert947.residue_add
#print axioms XuGap.MagneticSectionHilbert947.residue_smul
#print axioms XuGap.MagneticSectionHilbert947.magLinear
#print axioms XuGap.MagneticSectionHilbert947.residueLinear
#print axioms XuGap.MagneticSectionHilbert947.residueTuple
#print axioms XuGap.MagneticSectionHilbert947.tuple_norm_sq
#print axioms XuGap.MagneticSectionHilbert947.physical_inner_residue

#print axioms XuGap.MagneticSectionHilbert947.groundSection_residue
#print axioms XuGap.MagneticSectionHilbert947.groundSection_cross_zero
#print axioms XuGap.MagneticSectionHilbert947.groundSection_inner_overlap
