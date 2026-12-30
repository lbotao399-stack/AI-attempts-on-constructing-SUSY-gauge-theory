import Chiral

/-! Finite trace of the chiral grading on the massless kernel. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

variable {I : Type} [LinearOrder I] [Fintype I]

theorem trace_kernel_part (D G : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val)
    (ch : D * G = G * star D) (hc : ∀ i, (z i).re = Complex.normSq (z i)) :
    ∃ L : Op I, D * L = 0 ∧ star D * L = 0 ∧
      (∀ v : I → ℂ, D *ᵥ v = 0 → L *ᵥ v = v) ∧
      (G * (1 - D)).trace = (G * L).trace := by
  let f := fun i => if z i = 0 then (1:ℂ) else 0
  let L := V.val * Matrix.diagonal f * star V.val
  have left : star V.val * D = Matrix.diagonal z * star V.val := by
    rw [diag,← mul_assoc,← mul_assoc,V.property.1,one_mul]
  refine ⟨L,?_,?_,?_,?_⟩
  · have hz : (fun i => z i * f i) = fun _ => 0 := by
      funext i
      by_cases e : z i = 0 <;> simp [f,e]
    unfold L
    rw [← mul_assoc,← mul_assoc,mode_action D V z diag,
        mul_assoc V.val,Matrix.diagonal_mul_diagonal,hz,Matrix.diagonal_zero,mul_zero,zero_mul]
  · have hz : (fun i => star (z i) * f i) = fun _ => 0 := by
      funext i
      by_cases e : z i = 0 <;> simp [f,e]
    unfold L
    rw [← mul_assoc,← mul_assoc,star_action D V z diag,
        mul_assoc V.val,Matrix.diagonal_mul_diagonal,hz,Matrix.diagonal_zero,mul_zero,zero_mul]
  · intro v hv
    have he : Matrix.diagonal z *ᵥ (star V.val *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec,← left,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
    have hf : Matrix.diagonal f *ᵥ (star V.val *ᵥ v) = star V.val *ᵥ v := by
      funext i
      have hi := congrFun he i
      rw [Matrix.mulVec_diagonal,Pi.zero_apply] at hi
      rw [Matrix.mulVec_diagonal]
      by_cases ez : z i = 0
      · simp [f,ez]
      · rw [(mul_eq_zero.mp hi).resolve_left ez,mul_zero]
    unfold L
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hf,Matrix.mulVec_mulVec,V.property.2,
        Matrix.one_mulVec]
  · let A := star V.val * G * V.val
    have comm : Matrix.diagonal z * A = A * Matrix.diagonal (fun i => star (z i)) := by
      unfold A
      rw [← mul_assoc,← mul_assoc,← left,mul_assoc _ D,ch]
      simp only [mul_assoc,star_action D V z diag]
    have t (X : Op I) : (G * (V.val * X * star V.val)).trace = (A * X).trace := by
      unfold A
      rw [← mul_assoc,Matrix.trace_mul_cycle]
      simp only [mul_assoc]
    have one : 1 - D = V.val * (1 - Matrix.diagonal z) * star V.val := by
      rw [mul_sub,mul_one,sub_mul,V.property.2,diag]
    unfold L
    rw [one,t,t]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply,mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_diagonal]
    by_cases h : A i i = 0
    · simp [h]
    have hi := congrArg (fun X : Op I => X i i) comm
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at hi
    have real := mul_right_cancel₀ h (hi.trans (mul_comm _ _))
    have im := congrArg Complex.im real
    rw [Complex.star_def,Complex.conj_im] at im
    rcases circle_real _ (hc i) (by linarith) with e|e <;> simp [f,e]

variable {N : Side}

theorem trace_chiral (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (L : Op (Slots (N.val^4))) (dl : dir e U * L = 0) (sl : star (dir e U) * L = 0)
    (idL : ∀ v : Slots (N.val^4) → ℂ, dir e U *ᵥ v = 0 → L *ᵥ v = v)
    (a : ℂ) (aa : a * a = 1) :
    ((1/2:ℂ) • (L + a • (gamma e U * L))).trace = (chiralDim e U a : ℂ) := by
  obtain ⟨sq,ch⟩ := actual_chir e U h
  rw [← Matrix.trace_toLin'_eq]
  apply LinearMap.IsProj.trace (p:=chiralKernel e U a)
  constructor
  · intro v
    have zero : dir e U * (gamma e U * L) = 0 := by
      rw [← mul_assoc,ch,mul_assoc,sl,mul_zero]
    have gg : gamma e U * (gamma e U * L) = L := by rw [← mul_assoc,sq,one_mul]
    rw [chiral_mem,Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec]
    constructor
    · rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec,dl,zero,Matrix.zero_mulVec,smul_zero,add_zero,smul_zero]
    · rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec,gg,smul_comm a (1/2:ℂ),smul_add a,smul_smul a a,aa,one_smul,add_comm]
  · intro v hv
    rw [chiral_mem] at hv
    rw [Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec,idL v hv.1,hv.2,smul_smul a a,aa,one_smul]
    module

theorem trace_index (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    (gamma e U * (1 - dir e U)).trace = (chiralDifference e U : ℂ) := by
  obtain ⟨z,hz⟩ := resolve e U h
  obtain ⟨L,dl,sl,idL,ht⟩ := trace_kernel_part (dir e U) (gamma e U)
    hz.choose z hz.choose_spec (actual_chir e U h).2 (circle e U h z hz)
  have pos := trace_chiral e U h L dl sl idL 1 (by norm_num)
  have neg := trace_chiral e U h L dl sl idL (-1) (by norm_num)
  rw [ht,chiralDifference,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      ← pos,← neg,← Matrix.trace_sub]
  congr 1
  module

#print axioms trace_kernel_part
#print axioms trace_chiral
#print axioms trace_index
end Actual1655.Spectral
