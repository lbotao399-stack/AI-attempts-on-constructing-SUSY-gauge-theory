import XuGap.ActualStationaryDeckCharacter948

noncomputable section
namespace XuGap.ActualStationaryDeckCharacterPath948
open scoped BigOperators Matrix
open Matrix
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualStationaryDeckCharacter948
variable {n:ℕ} [NeZero n]

def charU (q:Fin 4 → ℂ) (U:Site n → Step → ColorMat):Site n → Step → ColorMat:=
  fun x a=>phase q x (stepVector a) • U x a

theorem char_path (q:Fin 4 → ℂ) (hq:∀i,q i≠0) (U:Site n → Step → ColorMat)
    (x:Site n) (l:List Step):
    matrixGridPath n (charU q U) x l=phase q x (displacement stepVector l) • matrixGridPath n U x l:=by
  induction l generalizing x with
  | nil=>simp [matrixGridPath,displacement,phase_zero]
  | cons a l ih=>
    simp only [matrixGridPath,charU,ih,displacement,smul_mul_smul_comm,smul_smul,List.map_cons,List.sum_cons,phase_add q hq]

theorem char_order (q:Fin 4 → ℂ) (hq:∀i,q i≠0) (U:Site n → Step → ColorMat) (x:Site n) (r:Index):
    matrixOrderTransport n (charU q U) x r=phase q x r • matrixOrderTransport n U x r:=by
  unfold matrixOrderTransport
  simp_rw [char_path q hq,orderWord_displacement,←Finset.smul_sum,smul_smul]
  rw [mul_comm (1/24:ℂ)]

theorem char_physical_order (q:Fin 4 → ℂ) (hq:∀i,q i≠0) (U:Site n → Step → ColorMat)
    (x:Site n) (r:Index):
    physicalOrderTransport n (charU q U) x r=phase q x r • physicalOrderTransport n U x r:=by
  rw [physicalOrderTransport_color,physicalOrderTransport_color,char_order q hq]
  exact colorLiftLM.map_smul _ _

omit [NeZero n] in theorem phase_op_norm (z:ℂ) (hz:‖z‖=1) (T:COp):
    ‖z • T‖=‖T‖:=by
  have hz0:z≠0:=norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have hu:‖z • T‖≤‖T‖:=by
    simpa only [hz,one_mul] using (ContinuousLinearMap.opNorm_smul_le z T)
  have hl:=ContinuousLinearMap.opNorm_smul_le z⁻¹ (z • T)
  rw [norm_inv,hz,inv_one,one_mul,smul_smul,inv_mul_cancel₀ hz0,one_smul] at hl
  exact le_antisymm hu hl

omit [NeZero n] in theorem charU_norm (q:Fin 4 → ℂ) (hq:∀i,‖q i‖=1) (U:Site n → Step → ColorMat)
    (h:∀x a,‖(colorLift (U x a):COp)‖≤1):
    ∀x a,‖(colorLift (charU q U x a):COp)‖≤1:=by
  intro x a
  have he:colorLift (charU q U x a)=phase q x (stepVector a) • colorLift (U x a):=colorLiftLM.map_smul _ _
  rw [he,phase_op_norm _ (phase_norm q hq _ _)]
  exact h x a

theorem char_concat_norm (q:Fin 4 → ℂ) (hq:∀i,‖q i‖=1) (U:Site n → Step → ColorMat)
    (x:Site n) (r s:Index):
    ‖physicalOrderTransport n (charU q U) x r*physicalOrderTransport n (charU q U) (torusShift n x r) s-
      physicalOrderTransport n (charU q U) x (r+s)‖=
    ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
      physicalOrderTransport n U x (r+s)‖:=by
  have h0:∀i,q i≠0:=fun i=>norm_ne_zero_iff.mp (by rw [hq];norm_num)
  simp only [char_physical_order q h0,smul_mul_smul_comm,smul_smul,←phase_add q h0]
  let F:=physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s
  let G:=physicalOrderTransport n U x (r+s)
  change ‖phase q x (r+s) • F-phase q x (r+s) • G‖=‖F-G‖
  rw [show phase q x (r+s) • F-phase q x (r+s) • G=phase q x (r+s) • (F-G) from (smul_sub _ _ _).symm,
    phase_op_norm _ (phase_norm q hq _ _)]

end XuGap.ActualStationaryDeckCharacterPath948
end
#print axioms XuGap.ActualStationaryDeckCharacterPath948.char_path
#print axioms XuGap.ActualStationaryDeckCharacterPath948.char_physical_order
#print axioms XuGap.ActualStationaryDeckCharacterPath948.charU_norm
#print axioms XuGap.ActualStationaryDeckCharacterPath948.char_concat_norm
