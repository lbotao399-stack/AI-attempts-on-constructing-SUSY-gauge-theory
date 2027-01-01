import ActualFreeTRegistration432
import ActualFreeCliffordRows432

/-! Actual S divergence on the same minimal separated Gaussian
pair. It is coefficientwise Maxwell+Bianchi plus Dirac, not
a numerical cancellation over the two smear shapes. -/
namespace ChargeCalibration
open LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

theorem spinor_Dirac_row (x : R4) (hx : x≠0) :
    (∑ μ, gammaSpin μ * (fun a b=>spinorFirst x μ a b))=0 := by
  have hp : (∑ μ, gammaSpin μ * gradient (oldNormal x) μ)=0 := by
    unfold gradient
    simp only [Matrix.mul_sub,Matrix.mul_smul,Finset.sum_sub_distrib,←Finset.sum_smul]
    have h1 : (∑ μ:Fin 4, gammaSpin μ*gammaSpin μ)=4 • (1:Dirac) := by
      simp [gamma_sq,Fin.sum_univ_four]
    rw [h1]
    have h2 : (∑ μ:Fin 4, (4*oldNormal x μ) •
      (gammaSpin μ*slash (oldNormal x))) =
      (4:ℂ) • (slash (oldNormal x)*slash (oldNormal x)) := by
      simp [slash,Finset.sum_mul,Finset.smul_sum,smul_mul_assoc,smul_smul]
    rw [h2,slash_sq (oldNormal_unit x hx)]
    simp [show (4:ℕ) • (1:Dirac)=(4:ℂ)•(1:Dirac) by norm_num]
  have hμ (μ : Fin 4) :
      (fun a b=>spinorFirst x μ a b)=
        (κ/(oldRadius x:ℂ)^4) • (gradient (oldNormal x) μ*chargeSpin) := by
    ext a b
    exact spinor_gradient x hx μ a b
  simp_rw [hμ,Matrix.mul_smul,←mul_assoc,←Finset.smul_sum,←Finset.sum_mul,hp,zero_mul,smul_zero]

def lowPlaneAt (p : Fin 6) : LowPlane :=
  ⟨(planeFirst p,planeSecond p),by fin_cases p <;> decide⟩

theorem lowPlaneAt_injective : Function.Injective lowPlaneAt := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [lowPlaneAt,planeFirst,planeSecond] at e ⊢ <;> decide

theorem lowPlaneAt_surjective : Function.Surjective lowPlaneAt := by
  intro p
  obtain ⟨⟨i,j⟩,h⟩ := p
  fin_cases i <;> fin_cases j <;> simp at h <;>
    first | omega | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ |
      exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩

def lowPlaneEquiv : Fin 6 ≃ LowPlane :=
  Equiv.ofBijective lowPlaneAt ⟨lowPlaneAt_injective,lowPlaneAt_surjective⟩

def curvColumn (x : R4) (q : LowPlane) : Fin 6→ℂ :=
  fun p=>curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 x

def curvDerivativeColumn (x : R4) (q : LowPlane) : CurvDerivative :=
  fun μ p=>curvatureFirst x μ (planeFirst p) (planeSecond p) q.1.1 q.1.2

theorem curvDerivative_maxwell (x : R4) (hx : x≠0) (q : LowPlane) :
    ∀ ν,maxwellRows (curvDerivativeColumn x q) ν=0 := by
  intro ν
  have hm := curvature_maxwell_row x (normSq_pos x hx).ne' ν q.1.1 q.1.2
  fin_cases ν <;>
    simp [maxwellRows,curvDerivativeColumn,planeFirst,planeSecond,Fin.sum_univ_four,
      curvatureFirst,greenThird,δ] at hm ⊢ <;> linear_combination hm

theorem curvDerivative_bianchi (x : R4) (hx : x≠0) (q : LowPlane) :
    ∀ t,bianchiRows (curvDerivativeColumn x q) t=0 := by
  intro t
  have hb := curvature_bianchi_row x (normSq_pos x hx).ne'
    (tripleFirst t) (tripleSecond t) (tripleThird t) q.1.1 q.1.2
  fin_cases t <;>
    simp [bianchiRows,curvDerivativeColumn,tripleFirst,tripleSecond,tripleThird,
      planeFirst,planeSecond,curvatureFirst,greenThird,δ] at hb ⊢ <;>
    linear_combination hb

/-- Actual first S derivative evaluated against any fixed second
curvature plane. The spinor column can be an arbitrary spectator
column. Both independent physical differential identities enter
the exact finite Sfirst/Ssecond factorization. -/
theorem S_pair_column_zero (x : R4) (hx : x≠0) (q : LowPlane) :
    Sfirst (curvDerivativeColumn x q) * (fun a b=>spinorKernel a b x) +
      Ssecond (curvColumn x q) (fun μ a b=>spinorFirst x μ a b)=0 := by
  apply literal_S_divergence
  · exact curvDerivative_maxwell x hx q
  · exact curvDerivative_bianchi x hx q
  · exact spinor_Dirac_row x hx

end
end ChargeCalibration

#print axioms ChargeCalibration.S_pair_column_zero

namespace ChargeCalibration
open LatticeGap GoT MeasureTheory Set LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Matrix
noncomputable section

def SPairLetter (μ α : Fin 4) (t : TPairIndex) : Raw :=
  currentSCoeff μ α t.1 t.2.1 •
    LinearJets.RadialGaussian.basisRaw (currentPairMonoid t.1 t.2.1 t.2.2)

theorem rawS_finite_basis (μ α : Fin 4) : rawS μ α=∑ t:TPairIndex,SPairLetter μ α t := by
  unfold rawS colorDotRaw
  simp only [SPairLetter,Finset.smul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  unfold LinearJets.RadialGaussian.basisRaw currentPairMonoid
  simp [word,FreeMonoid.ofList_cons,MonoidAlgebra.of_mul,map_mul,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem radial_expand_rawS (μ α : Fin 4) :
    LinearJets.RadialRaw.expand (rawS μ α)=rawS μ α := by
  simp [rawS,colorDotRaw,word,map_sum,map_mul,map_smul,
    radial_expand_curv_zero,radial_expand_gluino_zero]

def oldSTkernel (x : R4) (μ l α β : Fin 4) : ℂ :=
  3*∑ p : LowPlane,∑ q : LowPlane,∑ a : Fin 4,∑ b : Fin 4,
    currentSCoeff μ α p a*currentTCoeff l β q b*
      curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x*spinorKernel a b x

theorem actual_free_ST_point (x y : E4) (μ l α β : Fin 4) :
    pointRaw (![x,y]) (![rawS μ α,rawT l β]) =
      oldSTkernel (oldCoords (x-y)) μ l α β := by
  unfold pointRaw
  have h (i : Fin 2) : LinearJets.RadialRaw.expand (![rawS μ α,rawT l β] i)=
      ![rawS μ α,rawT l β] i := by
    fin_cases i
    · exact radial_expand_rawS _ _
    · exact radial_expand_rawT _ _
  simp_rw [h]
  rw [rawMoment_eq_universal,rawS_finite_basis,rawT_finite_basis,bilinear_raw_sum]
  simp only [SPairLetter,TPairLetter,bilinear_raw_smul,rawMoment_basis,Tpair_monoid_read]
  unfold oldSTkernel
  simp only [Fintype.sum_prod_type,←oldCoords_sub]
  simp_rw [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [Fin.sum_univ_three,Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm,
    Finset.mul_sum,Finset.sum_mul]
  ring

theorem oldSTkernel_smooth (μ l α β : Fin 4) :
    ContDiffOn ℝ ∞ (fun x=>oldSTkernel x μ l α β) nz := by
  unfold oldSTkernel
  apply contDiffOn_const.mul
  repeat' apply ContDiffOn.sum
  intro p _ q _ a _ b _
  exact ((contDiffOn_const.mul (curvature_smooth _ _ _ _)).mul (spinor_smooth a b))

def oldSTdiv (x : R4) (l α β : Fin 4) : ℂ :=
  3*∑ μ : Fin 4,∑ p : LowPlane,∑ q : LowPlane,∑ a : Fin 4,∑ b : Fin 4,
    currentSCoeff μ α p a*currentTCoeff l β q b*
    (curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2*spinorKernel a b x+
      curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x*spinorFirst x μ a b)

theorem oldSTdiv_derivative (x : R4) (hx : x≠0) (l α β : Fin 4) :
    (∑ μ : Fin 4,partial μ (fun y=>oldSTkernel y μ l α β) x)=oldSTdiv x l α β := by
  unfold oldSTkernel oldSTdiv partial
  simp_rw [fderiv_const_mul,fderiv_sum,fderiv_mul,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,smul_eq_mul,fderiv_const,ContinuousLinearMap.zero_apply]
  simp_rw [←partial,curvature_first x (normSq_pos x hx).ne',
    spinor_first x (normSq_pos x hx).ne',mul_zero,zero_mul,add_zero,zero_add]
  ring

theorem oldSTdiv_factor (x : R4) (l α β : Fin 4) :
    oldSTdiv x l α β =
      3*∑ q : LowPlane,∑ b : Fin 4,currentTCoeff l β q b*
      (Sfirst (curvDerivativeColumn x q)*(fun a b=>spinorKernel a b x)+
       Ssecond (curvColumn x q) (fun μ a b=>spinorFirst x μ a b)) α b := by
  unfold oldSTdiv
  simp only [Sfirst,Ssecond,gammaF,curvColumn,curvDerivativeColumn,currentSCoeff,
    Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
  -- Replace exactly the six increasing planes by their finite enumeration.
  simp_rw [←Equiv.sum_comp lowPlaneEquiv]
  simp [lowPlaneEquiv,lowPlaneAt,Fin.sum_univ_four]
  ring

theorem oldSTdiv_zero (x : R4) (hx : x≠0) (l α β : Fin 4) : oldSTdiv x l α β=0 := by
  rw [oldSTdiv_factor]
  simp_rw [S_pair_column_zero x hx,Matrix.zero_apply,mul_zero,Finset.sum_const_zero,mul_zero]

def physicalSKernel (μ : Fin 4) (z : E4) : ℂ :=
  oldSTkernel (oldCoords z) μ 3 0 3

theorem physicalS_smooth (μ : Fin 4) :
    ContDiffOn ℝ ∞ (physicalSKernel μ) {z:E4|z≠0} := by
  unfold physicalSKernel
  exact (oldSTkernel_smooth μ 3 0 3).comp oldCoords_smooth.contDiffOn
    (fun x hx=>fun e=>hx (oldCoords_injective (by simpa using e)))

theorem physicalS_derivative (μ : Fin 4) (x : E4) (hx : x≠0) :
    fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1)=
      partial μ (fun z=>oldSTkernel z μ 3 0 3) (oldCoords x) := by
  have hxn : oldCoords x≠0 := fun e=>hx (oldCoords_injective (by simpa using e))
  have hf := ((physicalS_smooth μ).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  have hline : HasDerivAt (line x (μ+1)) (EuclideanSpace.single (μ+1) 1) 0 := by
    simpa only [line,one_smul,zero_add] using
      (hasDerivAt_const (0:ℝ) x).add
        ((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single (μ+1) (1:ℝ)))
  have h := hf.hasFDerivAt.comp_hasDerivAt (f:=line x (μ+1)) 0 hline
  have he := partial_eq_oldLine (oldCoords x) μ
    (((oldSTkernel_smooth μ 3 0 3).contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))
  rw [he,←h.deriv]
  simp [physicalSKernel,oldCoords_line,line]

theorem physicalS_divergence (x : E4) (hx : x≠0) :
    (∑ μ : Fin 4,fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1))=0 := by
  have ho : oldCoords x≠0 := fun e=>hx (oldCoords_injective (by simpa using e))
  simp_rw [physicalS_derivative _ _ hx]
  rw [oldSTdiv_derivative _ ho,oldSTdiv_zero _ ho]

end
end ChargeCalibration

#print axioms ChargeCalibration.actual_free_ST_point
#print axioms ChargeCalibration.oldSTdiv_factor
#print axioms ChargeCalibration.physicalS_divergence

namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set LinearJets.RadialGaussian
open scoped BigOperators ContDiff Matrix
noncomputable section

theorem freeS_word_product (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (divergenceWord .S μ) =
      ∫ xy : E4×E4, profile [μ] F.pair.g xy.1*F.pair.gp xy.2*
        physicalSKernel μ (xy.1-xy.2) := by
  have h := (volume_preserving_finTwoArrow E4).integral_comp'
    (fun xy : E4×E4=>profile [μ] F.pair.g xy.1*F.pair.gp xy.2*
      physicalSKernel μ (xy.1-xy.2))
  rw [←h]
  unfold freeWordRead
  apply integral_congr_ae
  filter_upwards [] with X
  have hX : (![X 0,X 1]:Fin 2→E4)=X := by
    funext i; fin_cases i <;> rfl
  simp only [Function.comp_apply,MeasurableEquiv.finTwoArrow_apply]
  unfold freeWordIntegrand freeWordPoint
  simp only [divergenceWord,Fin.prod_univ_two,CalibrationSlot.label,CalibrationTag.raw,rawCurrent,
    ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,F.pair_g,F.pair_gp]
  rw [←hX,actual_free_ST_point]
  rfl

theorem freeS_word_derivative (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (divergenceWord .S μ) =
      -(∫ x, fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1)
          ∂F.pair.separation.law) := by
  let D : E4→ℂ := fun x=>fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1)
  have hDc : ContinuousOn D {z:E4|z≠0} :=
    ((physicalS_smooth μ).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
      (by simp)).clm_apply continuousOn_const
  have hD : Integrable D F.pair.separation.law := off_origin F.pair.separation hDc
  have hmeas : Measurable D := measurable_fderiv_apply_const ℝ _ _
  have hs := actual_free_pair_sep F
  have h1 : HasCompactSupport (profile [μ] F.pair.g) :=
    F.pair.compact.1.of_isClosed_subset isClosed_tsupport (ordinary_profile_support μ _)
  have hsep' := hs.mono_left (ordinary_profile_support μ _)
  have hi1 := separated_difference_integrable _ _ h1 F.pair.compact.2 hsep'
    (physicalSKernel μ) (physicalS_smooth μ).continuousOn
  have hi2 := separated_difference_integrable _ _ F.pair.compact.1 F.pair.compact.2 hs D hDc
  rw [freeS_word_product]
  exact derivative_difference_smear F.pair (physicalSKernel μ) hs (physicalS_smooth μ) μ D
    (fun _=>rfl) hmeas hD hi1 hi2

theorem actual_free_S (F : ActualFreeCalibration) : F.readings.S=0 := by
  change yDivergence (freeWordRead (F.base.read 1)) .S=0
  unfold yDivergence
  simp_rw [freeS_word_derivative]
  rw [Finset.sum_neg_distrib,←integral_finset_sum]
  · rw [show (∫ x, ∑ μ : Fin 4, fderiv ℝ (physicalSKernel μ) x
          (EuclideanSpace.single (μ+1) 1) ∂F.pair.separation.law)=0 from by
      calc
        _ = ∫ x, (0:ℂ) ∂F.pair.separation.law := by
          apply integral_congr_ae
          filter_upwards [F.pair.separation.bounds] with x hx
          exact physicalS_divergence x (point_ne F.pair.separation.hg hx.1)
        _ = 0 := integral_zero _ _]
    simp
  · intro μ _
    apply off_origin F.pair.separation
    exact ((physicalS_smooth μ).continuousOn_fderiv_of_isOpen
      isClosed_singleton.isOpen_compl (by simp)).clm_apply continuousOn_const

end
end ChargeCalibration

#print axioms ChargeCalibration.actual_free_S
