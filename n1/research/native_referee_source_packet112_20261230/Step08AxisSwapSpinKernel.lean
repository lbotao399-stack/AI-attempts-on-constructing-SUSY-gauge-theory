import Step08SpinLiftAlgebraKernel
namespace Paper
open Matrix Complex
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unit Clifford vector along the difference of two orthogonal axes. -/
theorem clifford_axis_difference_square (A B : Matrix n n ℂ) (r : ℂ)
    (hA : A*A=1) (hB : B*B=1) (hAB : A*B=-(B*A))
    (hr : r*r=1/2) :
    (r • (A-B))*(r • (A-B))=1 := by
  rw [smul_mul_smul_comm]
  have h : (A-B)*(A-B)=(2:ℂ) • (1:Matrix n n ℂ) := by
    calc
      _ = A*A+B*B-(A*B+B*A) := by noncomm_ring
      _ = _ := by rw [hA,hB,hAB,neg_add_cancel,sub_zero,two_smul]
  rw [h,smul_smul,show r*r*2=1 by rw [hr]; norm_num,one_smul]

theorem clifford_axis_difference_anticomm (A B H : Matrix n n ℂ) (r : ℂ)
    (hA : A*H=-(H*A)) (hB : B*H=-(H*B)) :
    (r • (A-B))*H= -(H*(r • (A-B))) := by
  rw [smul_mul_assoc,mul_smul_comm,sub_mul,hA,hB,mul_sub,←smul_neg]
  congr 1
  noncomm_ring

theorem clifford_axis_difference_charge (A B C : Matrix n n ℂ) (r : ℂ)
    (hA : Aᵀ*C=-(C*A)) (hB : Bᵀ*C=-(C*B)) :
    (r • (A-B))ᵀ*C= -(C*(r • (A-B))) := by
  rw [transpose_smul,transpose_sub,smul_mul_assoc,sub_mul,hA,hB,mul_smul_comm,mul_sub,←smul_neg]
  congr 1
  noncomm_ring

/-- General Pin lift formula for a unit Clifford vector G. The anticommutator
G H+H G=tI yields reflection of H by subtraction tG. -/
theorem clifford_reflection_anticommutator (P G H : Matrix n n ℂ) (t : ℂ)
    (hP : P*P=1) (hG : G*G=1) (hGP : G*P=-(P*G))
    (hHP : H*P=-(P*H)) (hGH : G*H+H*G=t • (1:Matrix n n ℂ)) :
    (I • (P*G))*H*(I • (P*G))=H-t • G := by
  rw [smul_mul_assoc,smul_mul_smul_comm,I_mul_I,neg_smul,one_smul]
  have h : P*G*H*(P*G)=G*H*G := by
    calc
      _ = P*G*(H*P)*G := by noncomm_ring
      _ = -(P*(G*P)*H*G) := by rw [hHP]; noncomm_ring
      _ = P*P*G*H*G := by rw [hGP]; noncomm_ring
      _ = _ := by rw [hP,one_mul]
  rw [h]
  have hh : G*H=t • (1:Matrix n n ℂ)-H*G := by rw [←hGH]; abel
  rw [hh,sub_mul,smul_mul_assoc,one_mul,mul_assoc H G G,hG,mul_one,neg_sub]

/-- Exchange two orthonormal gamma axes exactly. -/
theorem clifford_exchange_first (P A B : Matrix n n ℂ) (r : ℂ)
    (hP : P*P=1) (hA : A*A=1) (hB : B*B=1) (hAB : A*B=-(B*A))
    (hAP : A*P=-(P*A)) (hBP : B*P=-(P*B)) (hr : r*r=1/2) :
    (I • (P*(r • (A-B))))*A*(I • (P*(r • (A-B))))=B := by
  let G := r • (A-B)
  have hGA : G*A+A*G=(2*r) • (1:Matrix n n ℂ) := by
    dsimp [G]
    rw [smul_mul_assoc,mul_smul_comm,←smul_add]
    have h : (A-B)*A+A*(A-B)= (2:ℂ) • (1:Matrix n n ℂ) := by
      calc
        _ = A*A+A*A-(A*B+B*A) := by noncomm_ring
        _ = _ := by rw [hA,hAB,neg_add_cancel,sub_zero,two_smul]
    rw [h,smul_smul,mul_comm r 2]
  have hG := clifford_axis_difference_square A B r hA hB hAB hr
  have hGP := clifford_axis_difference_anticomm A B P r hAP hBP
  change (I • (P*G))*A*(I • (P*G))=B
  rw [clifford_reflection_anticommutator P G A (2*r) hP hG hGP hAP hGA]
  dsimp [G]
  rw [smul_smul,show 2*r*r=1 by rw [mul_assoc,hr];norm_num,one_smul]
  abel

theorem clifford_exchange_second (P A B : Matrix n n ℂ) (r : ℂ)
    (hP : P*P=1) (hA : A*A=1) (hB : B*B=1) (hAB : A*B=-(B*A))
    (hAP : A*P=-(P*A)) (hBP : B*P=-(P*B)) (hr : r*r=1/2) :
    (I • (P*(r • (A-B))))*B*(I • (P*(r • (A-B))))=A := by
  have hBA : B*A=-(A*B) := by rw [hAB,neg_neg]
  have h := clifford_exchange_first P B A r hP hB hA hBA hBP hAP hr
  rw [show r • (B-A)= -(r • (A-B)) by rw [←smul_neg,neg_sub],mul_neg,smul_neg,
      neg_mul,neg_mul_neg] at h
  exact h

#print axioms clifford_axis_difference_square
#print axioms clifford_axis_difference_anticomm
#print axioms clifford_axis_difference_charge
#print axioms clifford_reflection_anticommutator
#print axioms clifford_exchange_first
#print axioms clifford_exchange_second
end
end Paper
