import XuGap.ActualNativeGrade
import XuGap.ActualDiagonalMixedVariation
import XuGap.ActualDiagonalIdentity
import XuGap.ActualNativeOriginalTimeRegular

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (hp : ∀ n,0<e n)

omit [CompleteSpace H] in
theorem actualDiagonalZero_block (m : ℕ) :
    ((actualDiagonalZero S e hp).block hp m).limit U S e (fun n=>(hp n).le) = 0 := by
  apply hilbert_ext_embed
  intro u
  unfold NativeBoundedMap.limit
  simp only [mapHilbert_embed,ContinuousLinearMap.zero_apply]
  rw [← map_zero (embed U S e (fun n=>(hp n).le))]
  congr 1
  apply (equiv U S e (fun n=>(hp n).le)).injective
  apply Subtype.ext
  funext i
  change ((actualDiagonalZero S e hp).block hp m).data i (u.seq.val i)=0
  rw [ActualDiagonalOp.block_apply]
  rfl

omit [CompleteSpace H] in
theorem actualDiagonalZero_aux (m : ℕ)
    (x : (actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))) :
    ((actualDiagonalZero S e hp).rapid hp U).value _ x = 0 := by
  let A := actualDiagonalZero S e hp
  have h := actualDiagonal_core_exact U S e hp A.F A.degree A.raw A.cut m x hx
  change (A.rapid hp U).value _ x=(A.block hp m).limit U S e _ x at h
  rw [h,actualDiagonalZero_block U S e hp,ContinuousLinearMap.zero_apply]

omit [CompleteSpace H] in
theorem actualDiagonalZero_native : (actualDiagonalZero S e hp).native hp U = 0 := by
  let A := actualDiagonalZero S e hp
  let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (A.rapid hp U).value T.resolution x = 0
  have hd : Tendsto (fun n:ℕ=>(A.rapid hp U).value T.resolution (actualEnergyPlateauSmooth T n x))
      atTop (𝓝 ((A.rapid hp U).value T.resolution x)) := by
    obtain ⟨K,hK,herr⟩:=actualRapidBandMap_plateau_error T (A.rapid hp U) x
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht:Tendsto (fun n:ℕ=>K/(1+(n:ℝ))) atTop (𝓝 0):=by
      simpa [one_div,div_eq_mul_inv,add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K)
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>by rw [norm_sub_rev];exact herr n) ht
  apply tendsto_nhds_unique (hd.congr' ?_) tendsto_const_nhds
  exact Eventually.of_forall (fun n=>actualDiagonalZero_aux U S e hp (n+2) (actualEnergyPlateauSmooth T n x)
    (DFunLike.congr_fun (nativePlateau_aux_upper U S e (fun n=>(hp n).le) hp n)
      (x:Hilbert U S e (fun n=>(hp n).le))))

variable {ι L : Type*} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)
variable (F : ℕ → Module.End ℂ S.resolution.smooth) (hF : OriginalRowModel S e hp F)

theorem actualNativeRow_parity (p : Bool)
    (h : ∀ i, X.fields.grade.core * F i =
      if p then -(F i * X.fields.grade.core) else F i * X.fields.grade.core) :
    let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
    let G := actualNativeGrading X e hp U
    G.core * (actualRowRapid U S e hp F hF).linear T.resolution =
      if p then -((actualRowRapid U S e hp F hF).linear T.resolution * G.core)
      else (actualRowRapid U S e hp F hF).linear T.resolution * G.core := by
  let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let A := actualGradeOp X e hp
  let Z := actualDiagonalZero S e hp
  let zrow := actualDiagonalRow S e hp Z.F Z.degree Z.raw
  have hx (i : ℕ) : A.F i * F i + (if p then 1 else -1 : ℂ) • (F i * A.F i) = Z.F i := by
    change X.fields.grade.core * F i + (if p then 1 else -1:ℂ) • (F i * X.fields.grade.core) = 0
    rw [h i]
    cases p
    · simp only [Bool.false_eq_true,if_false,actualEnd_negOneSmul,add_neg_cancel]
    · simp only [if_true,one_smul,neg_add_cancel]
  have hh := actualDiagonal_mixed_native U S e hp A F Z.F hF zrow (if p then 1 else -1) hx
  change A.native hp U * (actualRowRapid U S e hp F hF).linear T.resolution +
    (if p then 1 else -1:ℂ) • ((actualRowRapid U S e hp F hF).linear T.resolution * A.native hp U) =
      Z.native hp U at hh
  rw [show Z.native hp U = 0 from actualDiagonalZero_native U S e hp] at hh
  dsimp only
  rw [actualNativeGrading_core]
  change A.native hp U * (actualRowRapid U S e hp F hF).linear T.resolution =
    if p then -((actualRowRapid U S e hp F hF).linear T.resolution * A.native hp U)
    else (actualRowRapid U S e hp F hF).linear T.resolution * A.native hp U
  cases p
  · simp only [Bool.false_eq_true,if_false,actualEnd_negOneSmul,← sub_eq_add_neg,sub_eq_zero] at hh
    exact hh
  · simp only [if_true,one_smul,add_eq_zero_iff_eq_neg] at hh
    exact hh

#print axioms XuGap.ActualUltraPreHilbert.actualDiagonalZero_block
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonalZero_aux
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonalZero_native
#print axioms XuGap.ActualUltraPreHilbert.actualNativeRow_parity
end ActualUltraPreHilbert
end XuGap
