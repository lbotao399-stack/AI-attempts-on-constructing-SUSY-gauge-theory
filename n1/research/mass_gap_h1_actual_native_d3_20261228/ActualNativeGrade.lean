import XuGap.ActualGradeOp
import XuGap.ActualPlateauConvergence
import XuGap.ActualFiniteBandUltralimitNativePlateauProduct
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (e:ℕ→ℝ) (hp:∀ n,0<e n) (U:Ultrafilter ℕ)
theorem actualOriginalGrade_sign_norm (x:H):‖X.fields.grade.sign x‖=‖x‖:=by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ) (X.fields.grade.sign x),
    ←ContinuousLinearMap.adjoint_inner_right,X.fields.grade.hermitian,X.fields.grade.involution,
    ←norm_eq_sqrt_re_inner (𝕜:=ℂ)]
def actualNativeGradeBounded : NativeBoundedMap S e where
  data:=fun _=>X.fields.grade.sign
  cost:=1
  normBound:=fun _=>ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v=>by rw [actualOriginalGrade_sign_norm X,one_mul])
  band M hM:=⟨M,hM,fun i v hv=>by
    let x:=originalSmoothCut S (e i*M) v
    have hx:(x:H)=v:=hv
    have h:=actualOriginalGrade_cut X e hp i M hM x
    have hfix:originalSmoothCut S (e i*M) x=x:=Subtype.ext (by
      change S.cut (e i*M) (S.cut (e i*M) v)=S.cut (e i*M) v
      rw [←ContinuousLinearMap.mul_apply,S.nested le_rfl])
    rw [hfix] at h
    change S.cut (e i*M) (X.fields.grade.sign x)=X.fields.grade.sign x at h
    simpa only [hx] using h⟩

def actualNativeGradeSign := (actualNativeGradeBounded X e hp).limit U S e (fun n=>(hp n).le)

theorem actualNativeGradeSign_invol (x:Hilbert U S e (fun n=>(hp n).le)):
    actualNativeGradeSign X e hp U (actualNativeGradeSign X e hp U x)=x:=by
  have h:actualNativeGradeSign X e hp U*actualNativeGradeSign X e hp U=1:=by
    apply hilbert_ext_embed
    intro u
    unfold actualNativeGradeSign NativeBoundedMap.limit
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply,mapHilbert_embed]
    congr 1
    apply (equiv U S e (fun n=>(hp n).le)).injective
    apply Subtype.ext
    funext i
    exact X.fields.grade.involution (u.seq.val i)
  exact DFunLike.congr_fun h x

theorem actualNativeGradeSign_herm:
    (actualNativeGradeSign X e hp U).adjoint=actualNativeGradeSign X e hp U:=by
  let G:=actualNativeGradeSign X e hp U
  have hc:‖G‖≤1:=NativeBoundedMap.limit_cost U S e (fun n=>(hp n).le) (actualNativeGradeBounded X e hp)
  have hn (x:Hilbert U S e (fun n=>(hp n).le)):‖G x‖=‖x‖:=by
    have h1 (v:Hilbert U S e (fun n=>(hp n).le)):‖G v‖≤‖v‖:=by
      simpa using G.le_of_opNorm_le hc v
    apply le_antisymm (h1 x)
    have h2:=h1 (G x)
    rw [show G (G x)=x from actualNativeGradeSign_invol X e hp U x] at h2
    exact h2
  let I : Hilbert U S e (fun n=>(hp n).le) →ₗᵢ[ℂ] Hilbert U S e (fun n=>(hp n).le):=
    ⟨G.toLinearMap,hn⟩
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪G y,x⟫_ℂ=⟪y,G x⟫_ℂ
  have hi:=I.inner_map_map y (G x)
  change ⟪G y,G (G x)⟫_ℂ=⟪y,G x⟫_ℂ at hi
  rwa [actualNativeGradeSign_invol X e hp U x] at hi

theorem actualNativeGrade_aux (m:ℕ)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))):
    ((actualGradeOp X e hp).rapid hp U).value _ x=actualNativeGradeSign X e hp U x:=by
  let A:=actualGradeOp X e hp
  have h:((A.block hp m).limit U S e (fun n=>(hp n).le))=
    actualNativeGradeSign X e hp U*scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m):=by
    apply hilbert_ext_embed
    intro u
    unfold actualNativeGradeSign NativeBoundedMap.limit scaledCut
    simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
    congr 1
    apply (equiv U S e (fun n=>(hp n).le)).injective
    apply Subtype.ext
    funext i
    change (A.block hp m).data i (u.seq.val i)=X.fields.grade.sign (S.cut (e i*m) (u.seq.val i))
    rw [A.block_apply hp]
    rfl
  change (A.rapid hp U).value _ x=_
  unfold ActualDiagonalOp.rapid
  rw [actualDiagonal_core_exact U S e hp A.F A.degree A.raw A.cut m x hx]
  change (A.block hp m).limit U S e _ x=_
  rw [h,ContinuousLinearMap.mul_apply,hx]

theorem actualNativeGrade_agreement
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth):
    ((actualGradeOp X e hp).rapid hp U).value _ x=actualNativeGradeSign X e hp U x:=by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let A:=(actualGradeOp X e hp).rapid hp U
  have hd:Tendsto (fun n:ℕ=>A.value T.resolution (actualEnergyPlateauSmooth T n x))
      atTop (𝓝 (A.value T.resolution x)):=by
    obtain ⟨K,hK,herr⟩:=actualRapidBandMap_plateau_error T A x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht:Tendsto (fun n:ℕ=>K/(1+(n:ℝ))) atTop (𝓝 0):=by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K)
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>by rw [norm_sub_rev];exact herr n) ht
  have ht: Tendsto (fun n:ℕ=>actualNativeGradeSign X e hp U (actualEnergyPlateauSmooth T n x))
      atTop (𝓝 (actualNativeGradeSign X e hp U x)):=
    (actualNativeGradeSign X e hp U).continuous.continuousAt.tendsto.comp (actualEnergyPlateau_tendsto T x)
  apply tendsto_nhds_unique (hd.congr' ?_) ht
  exact Eventually.of_forall fun n=>actualNativeGrade_aux X e hp U (n+2) (actualEnergyPlateauSmooth T n x)
    (DFunLike.congr_fun (nativePlateau_aux_upper U S e (fun n=>(hp n).le) hp n) (x:Hilbert U S e (fun n=>(hp n).le)))

def actualNativeGrading:Grading (actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth where
  sign:=actualNativeGradeSign X e hp U
  involution:=actualNativeGradeSign_invol X e hp U
  hermitian:=actualNativeGradeSign_herm X e hp U
  preserves:=fun x=>by
    rw [←actualNativeGrade_agreement X e hp U x]
    exact ((actualGradeOp X e hp).native hp U x).property

theorem actualNativeGrading_core:
    (actualNativeGrading X e hp U).core=(actualGradeOp X e hp).native hp U:=by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (actualNativeGrade_agreement X e hp U x).symm

#print axioms XuGap.ActualUltraPreHilbert.actualNativeGrade_agreement
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGrading
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGrading_core
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalGrade_sign_norm
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGradeSign_invol
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGradeSign_herm
#print axioms XuGap.ActualUltraPreHilbert.actualNativeGrade_aux
end ActualUltraPreHilbert
end XuGap
