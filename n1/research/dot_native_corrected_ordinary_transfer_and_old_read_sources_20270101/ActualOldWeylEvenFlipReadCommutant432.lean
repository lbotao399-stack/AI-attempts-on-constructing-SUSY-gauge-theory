import XuGap.ActualFiniteSU2OverlapU01
import ActualOldPhysicalPlaneReadCommutant432
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Actual finite odd-current charge sector, after the physical
increasing-plane bivector twist. The two proper diagonal even
flips are the literal native U01 gammaSpin matrices on each
true Weyl pair. A complete actual signed reading covariance
producer supplies the matrix intertwiner premises. Source-only. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

def actualOldWeylSlot432 (minus:Bool)(i:Fin 2):Fin 4:=
  ⟨i.val+(if minus then 2 else 0),by cases minus <;> simp <;> omega⟩

def actualOldWeylBivector432 (minus:Bool)(a b:Fin 4):
    Matrix (Fin 2) (Fin 2) ℂ:=
  fun i j=>(gammaSpin a*gammaSpin b)
    (actualOldWeylSlot432 minus i) (actualOldWeylSlot432 minus j)

theorem actualOldWeylBivector01_432 (minus:Bool):
    actualOldWeylBivector432 minus 0 1=
      (!![Complex.I,0;0,-Complex.I]:Matrix (Fin 2) (Fin 2) ℂ):=by
  ext i j
  cases minus <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualOldWeylBivector432,actualOldWeylSlot432,gammaSpin,
      Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.vecHead,Matrix.vecTail]

theorem actualOldWeylBivector02_432 (minus:Bool):
    actualOldWeylBivector432 minus 0 2=
      (!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℂ):=by
  ext i j
  cases minus <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualOldWeylBivector432,actualOldWeylSlot432,gammaSpin,
      Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.vecHead,Matrix.vecTail]

/-- Even two-axis flip spin action irreducible on the actual
physical two-slot Weyl sector, expressed directly as scalar
commutant. No assumed arbitrary Clifford realization. -/
theorem actualOldWeylEvenFlipCommutant432 (minus:Bool)
    (M:Matrix (Fin 2) (Fin 2) ℂ)
    (h1:Commute M (actualOldWeylBivector432 minus 0 1))
    (h2:Commute M (actualOldWeylBivector432 minus 0 2)):
    M=M 0 0 • 1:=by
  rw [actualOldWeylBivector01_432] at h1
  rw [actualOldWeylBivector02_432] at h2
  have h01:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>A 0 1) h1.eq
  have h10:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>A 1 0) h1.eq
  have hdiag:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>A 0 1) h2.eq
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h01 h10 hdiag
  have he01:M 0 1=0:=by
    have haux:(2*Complex.I)*(M 0 1)=0:=by linear_combination -h01
    exact (mul_eq_zero.mp haux).resolve_left (by norm_num [Complex.I_ne_zero])
  have he10:M 1 0=0:=by
    have haux:(2*Complex.I)*(M 1 0)=0:=by linear_combination h10
    exact (mul_eq_zero.mp haux).resolve_left (by norm_num [Complex.I_ne_zero])
  have hediag:M 0 0=M 1 1:=by exact hdiag
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply,he01,he10,←hediag]

abbrev ActualOldOddChargeReadIndex432:=ActualOldReadPlane432×Fin 2
abbrev ActualOldOddChargeReadMatrix432:=
  Matrix ActualOldOddChargeReadIndex432 ActualOldOddChargeReadIndex432 ℂ

def actualOldOddChargeReadBlock432 (M:ActualOldOddChargeReadMatrix432)
    (p q:ActualOldReadPlane432):Matrix (Fin 2) (Fin 2) ℂ:=
  fun i j=>M (p,i) (q,j)

def actualOldOddChargeReadScalar432 (M:ActualOldOddChargeReadMatrix432):
    Matrix ActualOldReadPlane432 ActualOldReadPlane432 ℂ:=
  fun p q=>M (p,0) (q,0)

def actualOldOddChargeReadScalarLift432
    (A:Matrix ActualOldReadPlane432 ActualOldReadPlane432 ℂ):
    ActualOldOddChargeReadMatrix432:=
  fun i j=>if i.2=j.2 then A i.1 j.1 else 0

theorem actualOldOddChargeReadBlockScalar432
    (minus:Bool)(M:ActualOldOddChargeReadMatrix432)
    (h1:∀p q,Commute (actualOldOddChargeReadBlock432 M p q)
      (actualOldWeylBivector432 minus 0 1))
    (h2:∀p q,Commute (actualOldOddChargeReadBlock432 M p q)
      (actualOldWeylBivector432 minus 0 2)):
    M=actualOldOddChargeReadScalarLift432 (actualOldOddChargeReadScalar432 M):=by
  ext i j
  rcases i with ⟨p,s⟩
  rcases j with ⟨q,t⟩
  have hb:=actualOldWeylEvenFlipCommutant432 minus
    (actualOldOddChargeReadBlock432 M p q) (h1 p q) (h2 p q)
  have he:=congrArg (fun B:Matrix (Fin 2) (Fin 2) ℂ=>B s t) hb
  simpa [actualOldOddChargeReadBlock432,actualOldOddChargeReadScalarLift432,
    actualOldOddChargeReadScalar432,Matrix.one_apply] using he

theorem actualOldOddChargeReadScalarLiftMul432
    (A B:Matrix ActualOldReadPlane432 ActualOldReadPlane432 ℂ):
    actualOldOddChargeReadScalarLift432 A*actualOldOddChargeReadScalarLift432 B=
      actualOldOddChargeReadScalarLift432 (A*B):=by
  ext i j
  rcases i with ⟨p,s⟩
  rcases j with ⟨q,t⟩
  simp only [actualOldOddChargeReadScalarLift432,Matrix.mul_apply,
    Fintype.sum_prod_type]
  by_cases h:s=t
  · subst t
    simp [Finset.sum_eq_single s]
  · simp only [h,if_false]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv:s=v
    · have hv':v≠t:=by simpa [hv] using h
      simp [hv,hv']
    · simp [hv]

/-- The physical signed-permutation scalar orbital receipt is
after the actual bivector twist. Together with the two actual
even-flip block constraints, both chronological charge matrices
are in the same commuting six-plane algebra. -/
theorem actualOldOddChargeReadTwoHistoriesCommute432
    (minus:Bool)(M N:ActualOldOddChargeReadMatrix432)
    (hM1:∀p q,Commute (actualOldOddChargeReadBlock432 M p q)
      (actualOldWeylBivector432 minus 0 1))
    (hM2:∀p q,Commute (actualOldOddChargeReadBlock432 M p q)
      (actualOldWeylBivector432 minus 0 2))
    (hN1:∀p q,Commute (actualOldOddChargeReadBlock432 N p q)
      (actualOldWeylBivector432 minus 0 1))
    (hN2:∀p q,Commute (actualOldOddChargeReadBlock432 N p q)
      (actualOldWeylBivector432 minus 0 2))
    (hMs:∀σ p q,actualOldOddChargeReadScalar432 M
      (actualOldReadPlaneMap432 σ p) (actualOldReadPlaneMap432 σ q)=
        actualOldOddChargeReadScalar432 M p q)
    (hNs:∀σ p q,actualOldOddChargeReadScalar432 N
      (actualOldReadPlaneMap432 σ p) (actualOldReadPlaneMap432 σ q)=
        actualOldOddChargeReadScalar432 N p q):
    M*N=N*M:=by
  have hm:=actualOldOddChargeReadBlockScalar432 minus M hM1 hM2
  have hn:=actualOldOddChargeReadBlockScalar432 minus N hN1 hN2
  calc
    M*N=actualOldOddChargeReadScalarLift432
      (actualOldOddChargeReadScalar432 M*actualOldOddChargeReadScalar432 N):=by
        rw [←actualOldOddChargeReadScalarLiftMul432,←hm,←hn]
    _=actualOldOddChargeReadScalarLift432
      (actualOldOddChargeReadScalar432 N*actualOldOddChargeReadScalar432 M):=by
        rw [actualOldReadPlaneOrbitCommute432 _ _ hMs hNs]
    _=N*M:=by rw [←actualOldOddChargeReadScalarLiftMul432,←hm,←hn]

end XuGap
#print axioms XuGap.actualOldWeylEvenFlipCommutant432
#print axioms XuGap.actualOldOddChargeReadTwoHistoriesCommute432
