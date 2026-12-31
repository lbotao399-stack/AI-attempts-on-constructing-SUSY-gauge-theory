import NativeHalfWordBinding432
import ActualPhysicalHalfWordPhase432

/-! Exact full reflected physical word diagonal read. The native Klein
sign is canceled on surviving parity and zero on the opposite parity.
Actual matrix grade, not arbitrary declared parity. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
open ActualHeatHalfWord432
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem native_odd_diag_zero (M : Carrier Q) (r : State Q)
    (h : Grade (klein Q) M true) : M r r=0 := by
  have h' := congrFun (congrFun h r) r
  change (klein Q*M) r r=(sign true • (M*klein Q)) r r at h'
  simp [klein,Matrix.diagonal_mul,Matrix.mul_diagonal,sign] at h'
  have ht : totalSign r≠0 := by
    intro hz
    have hh := total_unit r
    rw [hz,zero_mul] at hh
    norm_num at hh
  have he : 2*(totalSign r*M r r)=0 := by
    calc
      _ = totalSign r*M r r+totalSign r*M r r := by ring
      _ = -(M r r*totalSign r)+totalSign r*M r r :=
        congrArg (fun z=>z+totalSign r*M r r) h'
      _ = 0 := by ring
  rcases mul_eq_zero.mp he with h2|h0
  · norm_num at h2
  · exact (mul_eq_zero.mp h0).resolve_left ht

omit [Fintype Q] [DecidableEq Q] in
theorem physical_mismatch_grade (v : Bool) (w : List (Bool × ActualHeatHalfWord432.Mat Q))
    (h : v≠physicalParity w) : wordGrade v w=true := by
  have hprod : sign v * sign (physicalParity w) = -1 := by
    cases hv : v <;> cases hp : physicalParity w <;> simp [hv,hp,sign] at h ⊢
  have hs : sign (wordGrade v w) = -1 := by rw [physical_grade_sign,hprod]
  cases hg : wordGrade v w
  · simp [hg,sign] at hs
    norm_num at hs
  · rfl

theorem native_physical_upper_diag (w : List (Bool × Q)) (M : Carrier Q)
    (v : Bool) (r : State Q) (hM : Grade (klein Q) M v) :
    physicalReflectionPhase (nativeWordMatrices w) * (nativeUpperAction w M) r r =
      (M*(nativeLowerEnd w)ᴴ) r r := by
  classical
  let a := nativeWordMatrices w
  have hpair := native_upper_pair w M v hM
  by_cases h : v=physicalParity a
  · have hp := physical_phase_survives v a h
    rw [hpair]
    change physicalReflectionPhase a *
      (wordPhase v a * (M*(nativeLowerEnd w)ᴴ) r r) = _
    rw [← mul_assoc,hp,one_mul]
  · have hg := upper_grade (klein Q) a M v klein_star klein_unit
      (by
        intro q hq
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
        exact adjoint_odd_klein z.1 z.2) hM
    rw [physical_mismatch_grade v a h] at hg
    have hz : (nativeUpperAction w M) r r=0 := by
      rw [native_upper_action]
      exact native_odd_diag_zero _ r hg
    have hn : wordPhase v a≠0 := by
      have hp := physical_native_phase v a
      intro he
      rw [he,mul_zero] at hp
      have hv : -sign v≠0 := by cases v <;> simp [sign]
      exact (pow_ne_zero _ hv) hp.symm
    have hzero : (M*(nativeLowerEnd w)ᴴ) r r=0 := by
      have hp := congrFun (congrFun hpair r) r
      rw [hz] at hp
      change 0=wordPhase v a*(M*(nativeLowerEnd w)ᴴ) r r at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left hn
    rw [hz,hzero,mul_zero]

theorem nativeUpperAction_add (w : List (Bool × Q)) (M N : Carrier Q) :
    nativeUpperAction w (M+N)=nativeUpperAction w M+nativeUpperAction w N := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rcases q with ⟨p,i⟩
    simp only [nativeUpperAction,ih,map_add]

/-- The grade decomposition makes the reflected diagonal formula valid
for an arbitrary matrix, not just a homogeneous thermal grade. -/
theorem native_physical_upper_diag_all (w : List (Bool × Q)) (M : Carrier Q)
    (r : State Q) :
    physicalReflectionPhase (nativeWordMatrices w) * (nativeUpperAction w M) r r =
      (M*(nativeLowerEnd w)ᴴ) r r := by
  let K := klein Q
  let Mp : Carrier Q := (1/2:ℂ) • (M+K*M*K)
  let Mm : Carrier Q := (1/2:ℂ) • (M-K*M*K)
  have hKK : K*K=1 := klein_unit
  have hleft : K*(K*M*K)=M*K := by
    calc
      _ = (K*K)*M*K := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hKK,one_mul]
  have hright : (K*M*K)*K=K*M := by
    rw [Matrix.mul_assoc (K*M),hKK,mul_one]
  have hp : Grade K Mp false := by
    change K*Mp = (1:ℂ) • (Mp*K)
    rw [one_smul]
    unfold Mp
    rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,hleft,hright]
    rw [add_comm (K*M) (M*K)]
  have hm : Grade K Mm true := by
    change K*Mm = (-1:ℂ) • (Mm*K)
    rw [neg_one_smul]
    unfold Mm
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,hleft,hright,←smul_neg,neg_sub]
  have hs : Mp+Mm=M := by
    unfold Mp Mm
    rw [← smul_add]
    have he : M+K*M*K+(M-K*M*K)=M+M := by abel
    rw [he,smul_add,← add_smul]
    norm_num
  rw [← hs,nativeUpperAction_add,Matrix.add_apply,mul_add,add_mul,Matrix.add_apply,
    native_physical_upper_diag w Mp false r hp,native_physical_upper_diag w Mm true r hm]

/-- Exact physically reflected and positive-half whole-word diagonal.
The actual written order is upper on lower, no commuting halves. -/
theorem native_physical_pair_word (w z : List (Bool × Q)) (M : Carrier Q) (r : State Q) :
    physicalReflectionPhase (nativeWordMatrices w) *
      (nativeUpperAction w (nativeLowerAction z M)) r r =
      (nativeLowerEnd z*M*(nativeLowerEnd w)ᴴ) r r := by
  rw [native_physical_upper_diag_all,native_lower_action]

/-- Finite arbitrary linear combinations of whole ordered half words.
The right coefficient is conjugated, with (j,i) physical orientation. -/
def physicalHalfPolynomialEnd {J : Type} [Fintype J]
    (w : J→List (Bool × Q)) (c : J→ℂ) : Carrier Q :=
  ∑ j, c j • nativeLowerEnd (w j)

theorem native_physical_pair_polynomial {J K : Type} [Fintype J] [Fintype K]
    (w : J→List (Bool × Q)) (z : K→List (Bool × Q))
    (c : J→ℂ) (d : K→ℂ) (M : Carrier Q) (r : State Q) :
    (∑ i, ∑ j, star (c i)*d j*physicalReflectionPhase (nativeWordMatrices (w i))*
      (nativeUpperAction (w i) (nativeLowerAction (z j) M)) r r) =
      (physicalHalfPolynomialEnd z d*M*(physicalHalfPolynomialEnd w c)ᴴ) r r := by
  simp_rw [mul_assoc (star (c _)*d _),native_physical_pair_word]
  unfold physicalHalfPolynomialEnd
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Finset.sum_mul,
    Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end TwistedVacuum
#print axioms TwistedVacuum.native_odd_diag_zero
#print axioms TwistedVacuum.native_physical_upper_diag

#print axioms TwistedVacuum.native_physical_upper_diag_all

#print axioms TwistedVacuum.native_physical_pair_word
#print axioms TwistedVacuum.native_physical_pair_polynomial
