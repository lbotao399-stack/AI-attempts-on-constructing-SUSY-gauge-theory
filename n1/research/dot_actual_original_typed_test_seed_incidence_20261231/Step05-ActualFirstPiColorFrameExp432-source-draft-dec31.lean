import Step05ActualFirstPiColorAdjoint432
import ActualFrameExpScalarAndChord432

/-! Literal actual entire frame exponential and stored path
covariance under native pi-color conjugation. Same true
group Ubar/left-coordinate color, reverse predecessor order
preserved. This is a source for actual selected Gram covariance,
not a new fit or global Borel extension. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix

def actualFirstPiColorSign432 (a c:Fin 3):ℝ:=if a=c then 1 else -1

theorem actualFirstPiColorSignSq432 (a c:Fin 3):
    actualFirstPiColorSign432 a c*actualFirstPiColorSign432 a c=1:=by
  unfold actualFirstPiColorSign432
  split_ifs <;> norm_num

theorem actualFirstPiColorFrameLie432 (a:Fin 3)(v:Fin 3→ℝ):
    actualFrameLie (fun c=>actualFirstPiColorSign432 a c*v c)=
      fundamental (actualFirstPiColorGroup432 a)*actualFrameLie v*
        star (fundamental (actualFirstPiColorGroup432 a)):=by
  unfold actualFrameLie
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [actualFirstPiColorGroupMatrix432,Matrix.mul_smul,Matrix.smul_mul,
    actualFirstPiColorBasisConjugate432]
  by_cases h:a=c <;> simp [actualFirstPiColorSign432,h]

theorem actualFirstPiColorFrameExp432 (a:Fin 3)(v:Fin 3→ℝ):
    actualFrameExp (fun c=>actualFirstPiColorSign432 a c*v c)=
      fundamental (actualFirstPiColorGroup432 a)*actualFrameExp v*
        star (fundamental (actualFirstPiColorGroup432 a)):=by
  unfold actualFrameExp
  have hs:(∑c:Fin 3,(actualFirstPiColorSign432 a c*v c)^2)=∑c:Fin 3,(v c)^2:=by
    apply Finset.sum_congr rfl
    intro c _
    rw [mul_pow,pow_two,actualFirstPiColorSignSq432,one_mul]
  rw [hs,actualFirstPiColorFrameLie432]
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,fund_unitaryR]

variable {n:ℕ}[NeZero n]

def actualFirstPiColorField432 (a:Fin 3)(U:Config n):Config n:=
  fun e=>actualFirstPiColorGroup432 a*U e*(actualFirstPiColorGroup432 a)⁻¹

def actualFirstPiColorInput432 (a:Fin 3)(v:ActualFrameInput n):ActualFrameInput n:=
  fun q=>actualFirstPiColorSign432 a q.2*v q

theorem actualFirstPiColorFrameStep432
    (a:Fin 3)(U:Config n)(v:ActualFrameInput n)(x:Site n)(s:Step):
    actualFrameStepMatrix (actualFirstPiColorField432 a U)
      (actualFirstPiColorInput432 a v) x s=
      fundamental (actualFirstPiColorGroup432 a)*actualFrameStepMatrix U v x s*
        star (fundamental (actualFirstPiColorGroup432 a)):=by
  let g:=actualFirstPiColorGroup432 a
  let G:=fundamental g
  have hG:star G*G=1:=fund_unitaryL _
  cases s with
  | inl j=>
    unfold actualFrameStepMatrix actualFirstPiColorField432 actualFirstPiColorInput432
    rw [actualFirstPiColorFrameExp432,fund_mul,fund_mul,fund_inv]
    change (G*actualFrameExp (fun c=>v ((x,j),c))*star G)*
      (G*fundamental (U (x,j))*star G)=_
    noncomm_ring [hG]
  | inr j=>
    unfold actualFrameStepMatrix actualFirstPiColorField432 actualFirstPiColorInput432
    rw [show (fun c=>-(actualFirstPiColorSign432 a c*v ((retreat x j,j),c)))=
      (fun c=>actualFirstPiColorSign432 a c*(-v ((retreat x j,j),c))) by
        funext c;ring]
    rw [actualFirstPiColorFrameExp432]
    rw [show (g*U (retreat x j,j)*g⁻¹)⁻¹=
      g*(U (retreat x j,j))⁻¹*g⁻¹ by group,fund_mul,fund_mul,fund_inv g]
    change (G*fundamental ((U (retreat x j,j))⁻¹)*star G)*
      (G*actualFrameExp (fun c=>-v ((retreat x j,j),c))*star G)=_
    noncomm_ring [hG]

theorem actualFirstPiColorFramePath432
    (a:Fin 3)(U:Config n)(v:ActualFrameInput n)(x:Site n)(p:List Step):
    actualFramePathMatrix (actualFirstPiColorField432 a U)
      (actualFirstPiColorInput432 a v) x p=
      fundamental (actualFirstPiColorGroup432 a)*actualFramePathMatrix U v x p*
        star (fundamental (actualFirstPiColorGroup432 a)):=by
  let G:=fundamental (actualFirstPiColorGroup432 a)
  have hG:star G*G=1:=fund_unitaryL _
  induction p generalizing x with
  | nil=>simp [actualFramePathMatrix,fund_unitaryR]
  | cons s p ih=>
    simp only [actualFramePathMatrix,actualFirstPiColorFrameStep432,ih]
    change (G*actualFrameStepMatrix U v x s*star G)*
      (G*actualFramePathMatrix U v (stepEnd x s) p*star G)=_
    noncomm_ring [hG]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPiColorFramePath432
