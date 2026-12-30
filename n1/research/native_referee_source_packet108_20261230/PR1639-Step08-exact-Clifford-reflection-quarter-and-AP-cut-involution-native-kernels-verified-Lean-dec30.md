Exact pinned Lean4.32 trust-zero warningsAsError exit0 both modules; spin algebra two standard-three-axiom reports; AP coordinate four reports [propext, Quot.sound] only. From literal Clifford/charge identities derives S=iPG involution, SᵀCS=C, P/G flipped, other gamma unchanged, quarter kills C and CP and preserves CG. AP reflection r=2c+1−x with exact ZMod reverse link cut equivalence and involution, odd fine lift integer identity and sign preservation. Actual author gamma=YM.CF.gammaOp, gammaFive=grading definitionally per Step02.wilson_is/hermitian_is; native YM.CF.gammaOne/gammaSwap/gradingSwap and author Symmetry charge facts supply exact premises, actual author wrapper separate (direct finite matrix replay timed out). Mathematical full actual linear reflection independently U10 accepted, not OS. Source/log hashes:
5820edf73397eb4876ac0d99abd239bf98d028a18cdb233f55c3cc2acf4c7c7a  t06-uv20/donor/Step08SpinLiftAlgebraKernel.lean
782480d54dd44584608b71d622ceb331e0689b90b9f244c834ad946bd3c0d492  t06-uv20/donor/Step08SpinLiftAlgebraKernel.olean
d91a0fbadb435fbacb9ef7e4916beca79af551a79be6da2b1183fe38d3f3f298  t06-uv20/donor/Step08APCutReflectionKernel.lean
fe971fd32f2dd6dc6ddaa78cf3b9e2ac09c7dbb5a48088728b92334bc4261530  t06-uv20/donor/Step08APCutReflectionKernel.olean
41fc2acdeae6f7a51af2cd005cad2ff6a8a5205a39d4d034e6e98fd9095e91b8  t06-uv20/donor/step08-spin-lift-algebra-kernel-replay.log
a9426d5ea625241e238eb68f9e7baca2f909e3951f5b6d7b7669c3469d5289ca  t06-uv20/donor/step08-ap-cut-reflection-kernel-replay.log
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
namespace Paper
open Matrix Complex
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact reflection/quarter algebra from Clifford and charge identities,
without any continuum rotation assumption. -/
theorem clifford_reflection_quarter_algebra (C P G : Matrix n n ℂ)
    (hP2 : P*P=1) (hG2 : G*G=1) (hGP : G*P=-(P*G))
    (hPt : Pᵀ=P) (hPC : P*C=C*P) (hGC : Gᵀ*C=-(C*G)) :
    let S := I • (P*G)
    let R := I • P
    S*S=1 ∧ Sᵀ*C*S=C ∧ S*P*S= -P ∧ S*G*S= -G ∧
      Rᵀ*C*R= -C ∧ Rᵀ*(C*P)*R= -(C*P) ∧ Rᵀ*(C*G)*R=C*G := by
  dsimp only
  have hS2 : (I • (P*G))*(I • (P*G))=1 := by
    rw [smul_mul_smul_comm,I_mul_I,neg_smul,one_smul]
    have e : (P*G)*(P*G)= -1 := by
      calc
        _ = P*(G*P)*G := by noncomm_ring
        _ = _ := by rw [hGP,mul_neg,neg_mul,← mul_assoc,hP2,one_mul,hG2]
    rw [e,neg_neg]
  have hSt : (I • (P*G))ᵀ*C= C*(I • (P*G)) := by
    rw [transpose_smul,transpose_mul,hPt,smul_mul_assoc,mul_smul_comm,mul_assoc,hPC,
      ← mul_assoc,hGC,neg_mul]
    congr 1
    rw [mul_assoc,hGP, mul_neg,neg_neg]
  have hSp : (I • (P*G))*P= -(P*(I • (P*G))) := by
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc,hGP,mul_neg,smul_neg]
  have hSg : (I • (P*G))*G= -(G*(I • (P*G))) := by
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc P G G,hG2,mul_one,
      ← mul_assoc G P G,hGP,neg_mul,mul_assoc P G G,hG2,mul_one,smul_neg,neg_neg]
  have hR2 : (I • P)*(I • P)= -1 := by
    rw [smul_mul_smul_comm,I_mul_I,neg_smul,one_smul,hP2]
  have hRt : (I • P)ᵀ*C=C*(I • P) := by
    rw [transpose_smul,hPt,smul_mul_assoc,hPC,mul_smul_comm]
  have hRP : (I • P)*P=P*(I • P) := by rw [smul_mul_assoc,mul_smul_comm]
  have hRG : (I • P)*G= -(G*(I • P)) := by
    rw [smul_mul_assoc,mul_smul_comm,hGP,smul_neg,neg_neg]
  refine ⟨hS2,?_,?_,?_,?_,?_,?_⟩
  · rw [hSt,mul_assoc,hS2,mul_one]
  · rw [hSp,neg_mul,mul_assoc,hS2,mul_one]
  · rw [hSg,neg_mul,mul_assoc,hS2,mul_one]
  · rw [hRt,mul_assoc,hR2,mul_neg,mul_one]
  · rw [← mul_assoc,hRt,mul_assoc C,hRP,← mul_assoc C P,mul_assoc,hR2,mul_neg,mul_one]
  · rw [← mul_assoc,hRt,mul_assoc C,hRG,mul_neg,neg_mul,
      ← mul_assoc C G,mul_assoc,hR2,mul_neg,mul_one,neg_neg]

/-- Other Clifford generators anticommute with both factors of S, hence
commute with S and are unchanged by the reflection. -/
theorem clifford_reflection_other_gamma (P G H : Matrix n n ℂ)
    (hS2 : (I•(P*G))*(I•(P*G))=1)
    (hGH : G*H=-(H*G)) (hPH : P*H=-(H*P)) :
    (I•(P*G))*H*(I•(P*G))=H := by
  have h : (I•(P*G))*H=H*(I•(P*G)) := by
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc,hGH,mul_neg,← mul_assoc,hPH,neg_mul,neg_neg,mul_assoc]
  rw [h,mul_assoc,hS2,mul_one]

#print axioms clifford_reflection_quarter_algebra
#print axioms clifford_reflection_other_gamma
end
end Paper
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace Paper
noncomputable section
variable {n : ℕ}

def cutReflectionCoord (c x : ZMod n) : ZMod n := 2*c+1-x

/-- Exact AP seam is preserved under reversal of the reflected link. -/
theorem cutReflection_next_is_cut_iff (c x : ZMod n) :
    cutReflectionCoord c (x+1)=c ↔ x=c := by
  unfold cutReflectionCoord
  constructor
  · intro h
    linear_combination -h
  · intro h
    rw [h]
    ring

theorem cutReflection_involution (c x : ZMod n) :
    cutReflectionCoord c (cutReflectionCoord c x)=x := by
  unfold cutReflectionCoord
  ring

/-- On the integer lifts the actual odd-root embedding intertwines the coarse
and doubled-fine reflection with no displaced midpoint. -/
theorem odd_fine_reflection_lift (c x : ℤ) :
    2*(2*c+1-x)+1=4*c+4-(2*x+1) := by ring

theorem cutReflection_sign_preserved (c x : ZMod n) :
    (if cutReflectionCoord c (x+1)=c then (-1:ℤ) else 1) =
      (if x=c then (-1:ℤ) else 1) := by
  by_cases h : x=c <;> simp [cutReflection_next_is_cut_iff,h]

#print axioms cutReflection_next_is_cut_iff
#print axioms cutReflection_involution
#print axioms odd_fine_reflection_lift
#print axioms cutReflection_sign_preserved
end
end Paper
'Paper.clifford_reflection_quarter_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.clifford_reflection_other_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.cutReflection_next_is_cut_iff' depends on axioms: [propext, Quot.sound]
'Paper.cutReflection_involution' depends on axioms: [propext, Quot.sound]
'Paper.odd_fine_reflection_lift' depends on axioms: [propext, Quot.sound]
'Paper.cutReflection_sign_preserved' depends on axioms: [propext, Quot.sound]
