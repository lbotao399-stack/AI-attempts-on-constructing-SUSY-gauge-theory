import LinkSigns

/-!
The three real color axes are the Pauli Lie algebra basis. The constant
unitary B sends their components to the frozen symmetric-square basis.
The charge pairing is a bilinear form, so its transport uses transpose.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM.CF YM.CF.SU YM.CF.SU.Pair Complex
open scoped Matrix
namespace Actual1655.Transport

/-- Pauli matrices in the order x, y, z, indexed from zero. -/
def pauli : Sheet → Op F :=
  ![!![0,1;1,0], !![0,-I;I,0], !![1,0;0,-1]]

def generator (j : Sheet) : Op F := (-I / 2 : ℂ) • pauli j

/-- Coefficients in the dual basis for the bilinear form −2 tr(XY). -/
def coeff (i : Sheet) (X : Op F) : ℂ := -2 * (generator i * X).trace

def ad (U : E) : Op Sheet :=
  Matrix.of fun i j => coeff i (fund U * generator j * star (fund U))

/-- √2 / 2 is 1 / √2. The sign agrees with the supplier's B_c. -/
def B : Op Sheet :=
  !![I * rt / 2, rt / 2, 0;
     0, 0, -I;
     -I * rt / 2, rt / 2, 0]

private theorem rtPow : rt^2 = 2 := by rw [sq,rt_sq]
private theorem conjRt : (starRingEnd ℂ) rt = rt := rt_star

theorem B_det : B.det = -1 := by
  rw [Matrix.det_fin_three]
  simp [B]
  ring_nf
  simp [I_sq, rtPow]

theorem B_dual : Bᵀ * pairing = star B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,pairing,Sheet,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.star_apply,conjRt]

theorem B_unitary : B ∈ unitary (Op Sheet) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, Sheet,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.star_apply,conjRt] <;>
    ring_nf <;> simp [I_sq,rtPow,Complex.conj_ofNat] <;> ring

theorem B_pair : Bᵀ * pairing * B = 1 := by
  rw [B_dual]
  exact B_unitary.1

theorem generator_star (i : Sheet) : star (generator i) = -generator i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [generator,pauli,Matrix.star_apply] <;> ring

theorem generator_trace (i : Sheet) : (generator i).trace = 0 := by
  fin_cases i <;> simp [Matrix.trace_fin_two,generator,pauli]

theorem coeff_generator (i j : Sheet) :
    coeff i (generator j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [coeff, generator,pauli,Matrix.trace_fin_two,F] <;>
    ring_nf <;> simp [I_sq]

private theorem adjugate_eq (U : E) : (fund U).adjugate = star (fund U) := by
  have h : fund U * star (fund U) = 1 := (fund_U U).2
  calc
    _ = (fund U).adjugate * (fund U * star (fund U)) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc,Matrix.adjugate_mul, fund_det,one_smul,one_mul]

theorem ad_real (U : E) : cc (ad U) = ad U := by
  ext i j
  let Y := fund U * generator j * star (fund U)
  have yh : star Y = -Y := by
    unfold Y
    rw [star_mul,star_star,star_mul,generator_star,neg_mul,mul_neg,mul_assoc]
  have t : star (generator i * Y).trace = (generator i * Y).trace := by
    rw [← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,
      generator_star,yh,neg_mul_neg, Matrix.trace_mul_comm]
  change star ((-2 : ℂ) * (generator i * Y).trace) = _
  rw [star_mul',t,star_neg,star_ofNat]
  rfl

/- Physical Pauli adjoint action in exactly the frozen Sym² coordinates. -/
set_option maxHeartbeats 2400000 in
theorem ad_eq (U : E) : ad U = star B * each (fund U) * B := by
  ext i j
  change coeff i (fund U * generator j * star (fund U)) = _
  rw [← adjugate_eq,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp only [coeff,Matrix.trace_fin_two,Matrix.mul_apply] <;>
    simp [generator,pauli,B,each,Matrix.star_apply,F,Sheet,Fin.sum_univ_succ,conjRt] <;>
    ring_nf <;> simp [rtPow, I_sq, Complex.conj_ofNat] <;> ring

set_option maxHeartbeats 1200000 in
theorem expand (X : Op F) :
    ∑ i : Sheet, coeff i X • generator i = X - (X.trace / 2 : ℂ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.sum_apply, coeff, generator, pauli, Matrix.trace_fin_two,
          Matrix.mul_apply, F, Sheet, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [I_sq] <;> ring

theorem ad_expand (U : E) (j : Sheet) :
    ∑ i : Sheet, ad U i j • generator i = fund U * generator j * star (fund U) := by
  have z : (fund U * generator j * star (fund U)).trace = 0 := by
    rw [Matrix.trace_mul_cycle, show star (fund U) * fund U = 1 from (fund_U U).1,
        one_mul, generator_trace]
  unfold ad
  simp only [Matrix.of_apply]
  rw [expand,z,zero_div,zero_smul,sub_zero]

theorem ad_inter (U : E) : each (fund U) * B = B * ad U := by
  rw [ad_eq,← mul_assoc,← mul_assoc,show B * star B = 1 from B_unitary.2,one_mul]

theorem ad_det (U : E) : (ad U).det = 1 := by
  have h := congrArg Matrix.det (ad_inter U)
  rw [Matrix.det_mul,Matrix.det_mul,each_det,B_det] at h
  simpa using h.symm

theorem ad_unitary (U : E) : ad U ∈ unitary (Op Sheet) := by
  rw [ad_eq]
  exact (unitary _).mul_mem ((unitary _).mul_mem (Unitary.star_mem B_unitary) (each_mem U)) B_unitary

theorem ad_orthogonal (U : E) : (ad U)ᵀ * ad U = 1 := by
  have h := congrArg Matrix.transpose (ad_real U)
  rw [cc,Matrix.transpose_transpose] at h
  rw [← h]
  exact (ad_unitary U).1

/-- The symmetric-square section uses the invariant two-spinor form. -/
def epsilon : Op F := !![0,1;-1,0]

def symCoord (Y : Op F) : Sheet → ℂ := ![Y 0 0,rt * Y 0 1,Y 1 1]

/-- The factor √2 gives Hilbert-Schmidt norm one for the vector mapped to
the symmetric square. The physical generators remain −iσⱼ/2. -/
theorem B_col (j : Sheet) :
    B.col j = symCoord ((rt • generator j) * epsilon) := by
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.col, symCoord, B, generator, pauli, epsilon, F] <;>
    ring_nf <;> simp [rtPow] <;> ring

theorem ad_one : ad 1 = 1 := by
  rw [ad_eq, fund_one, each_one, mul_one]
  exact B_unitary.1

theorem ad_mul (U V : E) : ad (U * V) = ad U * ad V := by
  rw [ad_eq, fund_mul, each_mul, mul_assoc, mul_assoc, ad_inter V,
    ← mul_assoc, ← mul_assoc, ← ad_eq U]

theorem ad_conjugation (U : E) :
    B * ad U * star B = each (fund U) := by
  rw [← ad_inter, mul_assoc, show B * star B = 1 from B_unitary.2, mul_one]

#print axioms B_unitary
#print axioms B_det
#print axioms B_dual
#print axioms B_pair
#print axioms generator_star
#print axioms generator_trace
#print axioms coeff_generator
#print axioms ad_real
#print axioms ad_eq
#print axioms expand
#print axioms ad_expand
#print axioms ad_inter
#print axioms ad_det
#print axioms ad_unitary
#print axioms ad_orthogonal
#print axioms B_col
#print axioms ad_one
#print axioms ad_mul
#print axioms ad_conjugation

#print axioms rtPow
#print axioms conjRt
#print axioms adjugate_eq
end Actual1655.Transport
