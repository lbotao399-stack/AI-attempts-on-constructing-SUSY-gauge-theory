import ActualOldNativeDifferentiableUniformRealLowerAtWidth432
import ActualOldNativeMatrixSeamRealCenter432
import ActualHistoryUniformContourDet432
import ActualHistoryMatrixEntryDetBound432

/-! Literal C3 circle, its exact spectral distance and uniform complex
determinant/resolvent enclosure. The supplied real spectral interval
is the true interval from the separately populated native scheduled row. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Matrix BigOperators Matrix.Norms.Elementwise

def actualOldNativeRootContourPoint432(m M t:ℝ):ℂ:=
  (((m+M)/2:ℝ):ℂ)+((M/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))

def actualOldNativeRootContourMatrix432 {I:Type}[DecidableEq I](B:HistMomentum→Matrix I I ℂ)
    (m M:ℝ)(p:HistMomentum)(t:ℝ):Matrix I I ℂ:=
  actualOldNativeRootContourPoint432 m M t • (1:Matrix I I ℂ)-B p

theorem actualOldNativeRootContourRadius432(m M t:ℝ)(hM:0≤M):
    ‖actualOldNativeRootContourPoint432 m M t-(((m+M)/2:ℝ):ℂ)‖=M/2:=by
  unfold actualOldNativeRootContourPoint432
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Complex.norm_exp]
  have he:((2*Real.pi:ℂ)*Complex.I*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  rw [he,Real.exp_zero,mul_one]

theorem actualOldNativeRootContourDistance432(m M t x:ℝ)(hm:0<m)(hmM:m≤M)(hx:m≤x)(hx':x≤M):
    m/2≤‖actualOldNativeRootContourPoint432 m M t-(x:ℂ)‖:=by
  let z:=actualOldNativeRootContourPoint432 m M t
  let c:ℝ:=(m+M)/2
  have hM0:0≤M:=hm.le.trans hmM
  have h:=actualOldNativeRootContourRadius432 m M t hM0
  have hb:|x-c|≤(M-m)/2:=abs_le.mpr ⟨by dsimp [c];linarith,by dsimp [c];linarith⟩
  have ht:‖z-(c:ℂ)‖≤‖z-(x:ℂ)‖+‖(x:ℂ)-(c:ℂ)‖:=by
    calc
      _=‖(z-(x:ℂ))+((x:ℂ)-(c:ℂ))‖:=by congr 1;ring
      _≤_:=norm_add_le _ _
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  change ‖z-(c:ℂ)‖=M/2 at h
  linarith

theorem actualOldNativeRootContourPointBounds432(m M t:ℝ)(hm:0<m)(hmM:m≤M):
    0<(actualOldNativeRootContourPoint432 m M t).re∧
      ‖actualOldNativeRootContourPoint432 m M t‖≤m+M+1:=by
  have h:=actualOldNativeRootContourRadius432 m M t (hm.le.trans hmM)
  have hb:=Complex.abs_re_le_norm
    (actualOldNativeRootContourPoint432 m M t-(((m+M)/2:ℝ):ℂ))
  rw [h] at hb
  simp only [Complex.sub_re,Complex.ofReal_re] at hb
  constructor
  · linarith [(abs_le.mp hb).1]
  · unfold actualOldNativeRootContourPoint432
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (show 0≤(m+M)/2 by linarith),abs_of_nonneg (show 0≤M/2 by linarith),Complex.norm_exp]
    have he:((2*Real.pi:ℂ)*Complex.I*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
    rw [he,Real.exp_zero,mul_one]
    linarith

theorem actualOldNativeMatrixDetDifferentiableAt432 {I:Type}[Fintype I][DecidableEq I]
    (A:HistMomentum→Matrix I I ℂ)(p:HistMomentum)
    (hA:∀i j,DifferentiableAt ℂ (fun q=>A q i j) p):
    DifferentiableAt ℂ (fun q=>(A q).det) p:=by
  simp_rw [Matrix.det_apply]
  fun_prop

theorem actualOldNativeRootContourUniformSafe432 {I:Type}[Fintype I][DecidableEq I]
    (B:HistMomentum→Matrix I I ℂ)(m M w C:ℝ)
    (hm:0<m)(hmM:m≤M)(hw:0<w)(hw':w≤Real.pi/2)(hC:0≤C)
    (hA:∀p∈actualHistoryComplexBox432 w,∀i j,DifferentiableAt ℂ (fun q=>B q i j) p)
    (hB:∀p∈actualHistoryComplexBox432 w,∀i j,‖B p i j‖≤C)
    (hS:ActualOldNativeMatrixSeam432 B w)
    (hHerm:∀p,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→(B p).IsHermitian)
    (hSpec:∀p hp,∀i,m≤(hHerm p hp).eigenvalues i∧(hHerm p hp).eigenvalues i≤M):
    let E:=m+M+1+C
    let d:=(m/2)^(Fintype.card I)
    let V:=(Nat.factorial (Fintype.card I):ℝ)*E^(Fintype.card I)
    let v:=actualHistoryUniformShrinkWidth432 w V d
    0<v∧v≤w/2∧∀p∈actualHistoryComplexBox432 v,∀t:ℝ,
      d/2≤‖(actualOldNativeRootContourMatrix432 B m M p t).det‖∧
      ∀i j,‖(actualOldNativeRootContourMatrix432 B m M p t)⁻¹ i j‖≤
        (Nat.factorial (Fintype.card I):ℝ)*(max E 1)^(Fintype.card I)/(d/2):=by
  let E:=m+M+1+C
  let d:=(m/2)^(Fintype.card I)
  let V:=(Nat.factorial (Fintype.card I):ℝ)*E^(Fintype.card I)
  let v:=actualHistoryUniformShrinkWidth432 w V d
  have hM0:0≤M:=hm.le.trans hmM
  have hE:0≤E:=by unfold E;positivity
  have hd:0<d:=by unfold d;positivity
  have hV:0≤V:=by unfold V;positivity
  have hEntry:∀p∈actualHistoryComplexBox432 w,∀t i j,
      ‖actualOldNativeRootContourMatrix432 B m M p t i j‖≤E:=by
    intro p hp t i j
    have hi:‖(1:Matrix I I ℂ) i j‖≤1:=by by_cases h:i=j <;> simp [Matrix.one_apply,h]
    unfold actualOldNativeRootContourMatrix432
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact (add_le_add
      (mul_le_mul (actualOldNativeRootContourPointBounds432 m M t hm hmM).2 hi (norm_nonneg _) (by positivity))
      (hB p hp i j)).trans_eq (by unfold E;ring)
  have hReal:∀p∈actualHistoryComplexBox432 w,(∀i,(p i).im=0)→∀t,
      d≤‖(actualOldNativeRootContourMatrix432 B m M p t).det‖:=by
    intro p hp hr t
    let q:=actualHistoryRealCenter432 p
    have hq:=actualHistoryRealCenterFundamental432 p hr
      (fun i=>(hp i).1.le.trans (by linarith))
    have hqp:∀i,(q i).im=0∧|(q i).re|≤Real.pi:=fun i=>⟨hq.1 i,hq.2 i⟩
    have hEq:B q=B p:=actualOldNativeMatrixSeamRealCenter432 B w hw hw' hS p hp
    unfold actualOldNativeRootContourMatrix432
    rw [←hEq]
    exact actualHistHermitianContourDetLower432 (B q) (hHerm q hqp) _ _ (by positivity)
      (fun i=>actualOldNativeRootContourDistance432 m M t _ hm hmM (hSpec q hqp i).1 (hSpec q hqp i).2)
  have hD:∀t:ℝ,0<v∧v≤w/2∧∀p∈actualHistoryComplexBox432 v,
      d/2≤‖(actualOldNativeRootContourMatrix432 B m M p t).det‖:=by
    intro t
    exact actualOldNativeDifferentiableUniformRealLowerAtWidth432
      (fun p=>(actualOldNativeRootContourMatrix432 B m M p t).det) w V d hw hV hd
      (fun p hp=>actualOldNativeMatrixDetDifferentiableAt432 _ p
        (fun i j=>by unfold actualOldNativeRootContourMatrix432;simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];exact (DifferentiableAt.sub (by fun_prop) (hA p hp i j))))
      (fun p hp=>actualHistoryMatrixDetEntryBound432 _ E hE (hEntry p hp t))
      (fun p hp hr=>hReal p hp hr t)
  refine ⟨(hD 0).1,(hD 0).2.1,?_⟩
  intro p hp t
  have hDp: d/2≤‖(actualOldNativeRootContourMatrix432 B m M p t).det‖:=(hD t).2.2 p hp
  have hpw:p∈actualHistoryComplexBox432 w:=fun i=>⟨(hp i).1.trans_le (by linarith [(hD 0).2.1]),(hp i).2.trans_le (by linarith [(hD 0).2.1])⟩
  exact ⟨hDp,fun i j=>actualHistoryMatrixInverseEntryBound432 _ E (d/2) hE (by positivity) hDp (hEntry p hpw t) i j⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRootContourUniformSafe432
