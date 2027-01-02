import Paper.Positivity

/-! # The physical projections and the antisymmetric overlap kernel

In the conventions of Paper.Step02 the overlap operator is D. Its
Grassmann kernel is C D. The Fock form J is C γ₅, hence the two kernels
are related to the same projection difference by distinct left factors.
-/

namespace Paper.Occupied
open Matrix YM.CF
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Positive spectral projection of the actual Hermitian Wilson matrix. -/
def physicalP (cut : Lattice N) (U : GaugeField N) : FieldOp N :=
  projector (hermitianWilson cut U)

/-- The positive-chirality reference projection. -/
def physicalQ (N : ℕ+) : FieldOp N := (1/2 : ℝ) • (1 + onSpin gammaFive)

/-- Real skew pairing on the component space. -/
def physicalJ (N : ℕ+) : FieldOp N := onSpin realForm

theorem physicalP_projection (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    IsStarProjection (physicalP cut U) := by
  have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
  rw [hermitian_is] at s
  exact s.projection

theorem physicalQ_projection (N : ℕ+) : IsStarProjection (physicalQ N) := by
  have hg : star (onSpin (N:=N) gammaFive) = onSpin gammaFive := by
    rw [← spin_is,YM.CF.Lat.spin_adj]
    congr 1
    exact YM.CF.gradingAdj
  rw [isStarProjection_iff',physicalQ]
  constructor
  · rw [smul_mul_smul_comm,add_mul,one_mul,mul_add,mul_one,spin_mul,five_sq,spin_one]
    module
  · rw [star_smul,star_trivial,star_add,star_one,hg]

theorem physicalJ_skew (N : ℕ+) : (physicalJ N)ᵀ = -physicalJ N := by
  have hs : realFormᵀ = -realForm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realForm]
  rw [physicalJ,spin_transpose,hs,spin_neg]

theorem physicalJ_orthogonal (N : ℕ+) : (physicalJ N)ᵀ * physicalJ N = 1 := by
  rw [physicalJ,spin_transpose,spin_mul,real_unit,spin_one]

theorem physicalJ_real (N : ℕ+) : (physicalJ N).map star = physicalJ N := by
  have he : realForm.map star = realForm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realForm]
  rw [physicalJ,spin_conj,he]

theorem physicalJ_unitary (N : ℕ+) : physicalJ N ∈ unitary (Op (Component N)) := by
  have he : star (physicalJ N) = (physicalJ N)ᵀ := by
    ext i j
    exact congrFun (congrFun (physicalJ_real N) j) i
  constructor
  · rw [he,physicalJ_orthogonal]
  · rw [he,physicalJ_skew,mul_neg,← neg_mul,← physicalJ_skew,physicalJ_orthogonal]

theorem physicalQ_intertwines (N : ℕ+) :
    (physicalQ N)ᵀ * physicalJ N = physicalJ N * physicalQ N := by
  rw [physicalQ,transpose_smul,transpose_add,transpose_one,spin_transpose,five_transpose,
    smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,
    physicalJ,spin_mul,spin_mul,five_real]

private lemma charge_five : chargeConj * gammaFive = realForm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chargeConj,gammaFive,realForm,Matrix.mul_apply,Fin.sum_univ_four]

/-- The undeformed overlap matrix in projector coordinates. -/
theorem physical_massless (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    onSpin gammaFive * (physicalP cut U - (1 - physicalQ N)) = massive cut U 0 := by
  rw [show massive cut U 0 = overlap cut U by simp [massive],
    ← overlap_is cut U h,overlap_split,hermitian_is,physicalP,physicalQ]
  simp only [mul_sub,mul_one,mul_smul_comm,mul_add,spin_mul,five_sq,spin_one]
  module

/-- The Fock skew form gives precisely the Gaussian kernel C D. -/
theorem physical_kernel (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    physicalJ N * (physicalP cut U - (1 - physicalQ N)) =
      onSpin chargeConj * massive cut U 0 := by
  rw [← physical_massless cut U h,← mul_assoc,spin_mul,charge_five,physicalJ]

theorem physical_reference (N : ℕ+) :
    physicalJ N * (physicalQ N - (1 - physicalQ N)) = onSpin chargeConj := by
  have h : physicalQ N - (1 - physicalQ N) = onSpin gammaFive := by
    unfold physicalQ
    module
  rw [h,physicalJ,spin_mul,← charge_five,mul_assoc,five_sq,mul_one]

theorem physicalP_intertwines (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    (physicalP cut U)ᵀ * physicalJ N = physicalJ N * physicalP cut U := by
  have hd : (1 - physicalQ N)ᵀ * physicalJ N = physicalJ N * (1 - physicalQ N) := by
    rw [transpose_sub,transpose_one,sub_mul,one_mul,physicalQ_intertwines,mul_sub,mul_one]
  have ht := massive_skew cut U h 0
  rw [← physical_kernel cut U h,transpose_mul,physicalJ_skew,mul_neg,neg_inj,
    transpose_sub,sub_mul,hd,mul_sub (physicalJ N) (physicalP cut U)] at ht
  exact sub_left_inj.mp ht

/-- Interpolation with the reference kernel yields the mass convention
of Paper.massive for every real m. -/
theorem physical_massive_kernel (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (m : ℝ) :
    physicalJ N * ((m • physicalQ N + (1-m) • physicalP cut U) - (1 - physicalQ N)) =
      onSpin chargeConj * massive cut U m := by
  have e : m • physicalQ N + (1-m) • physicalP cut U - (1 - physicalQ N) =
      m • (physicalQ N - (1 - physicalQ N)) +
      (1-m) • (physicalP cut U - (1 - physicalQ N)) := by module
  rw [e,mul_add,mul_smul_comm,mul_smul_comm,physical_reference,physical_kernel cut U h]
  simp only [massive,zero_smul,zero_add,sub_zero,one_smul,mul_add,mul_smul_comm,mul_one]

/-- The reference rank counts two spin states and three colours per site. -/
theorem physicalQ_trace (N : ℕ+) : (physicalQ N).trace = ((6 * N.val^4 : ℕ) : ℂ) := by
  have e : trace (onSpin (N:=N) gammaFive) = 0 := by
    rw [Matrix.trace,Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    have d0 : gammaFive 0 0 = 1 := rfl
    have d1 : gammaFive 1 1 = 1 := rfl
    have d2 : gammaFive 2 2 = -1 := rfl
    have d3 : gammaFive 3 3 = -1 := rfl
    norm_num [Fintype.sum_prod_type,onSpin,Matrix.diag_apply,Fin.sum_univ_four,
      Fin.sum_univ_three,d0,d1,d2,d3]
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  rw [physicalQ,Matrix.trace_smul,Matrix.trace_add,e,add_zero,Matrix.trace_one]
  simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,Complex.real_smul]
  push_cast
  ring

/-- The original complex Pfaffian ratio, with the source and orientation
left untouched, follows for all masses and arbitrary pair sources. -/
theorem physical_gluino_integral (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (m : ℝ) (S : FieldOp N) :
    pfaffian (pairs N)
        (physicalJ N * ((m • physicalQ N + (1-m) • physicalP cut U) - (1 - physicalQ N)) + S) /
      pfaffian (pairs N) (physicalJ N * (physicalQ N - (1 - physicalQ N))) =
      gluinoIntegral cut U m S := by
  rw [physical_massive_kernel cut U h,physical_reference]
  rfl

/-- All finite Fock hypotheses, without any ordering on Component N. -/
theorem physical_fock_data (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    let P := projector (hermitianWilson cut U)
    let Q := (1/2 : ℝ) • (1 + onSpin (N:=N) gammaFive)
    let J := onSpin (N:=N) realForm
    IsStarProjection P ∧ IsStarProjection Q ∧ Jᵀ = -J ∧ Jᵀ * J = 1 ∧
    J ∈ unitary (Op (Component N)) ∧ Qᵀ * J = J * Q ∧ Pᵀ * J = J * P ∧
    J * (P - (1 - Q)) = onSpin chargeConj * massive cut U 0 ∧
    J * (Q - (1 - Q)) = onSpin chargeConj :=
  ⟨physicalP_projection cut U h,physicalQ_projection N,physicalJ_skew N,
    physicalJ_orthogonal N,physicalJ_unitary N,physicalQ_intertwines N,
    physicalP_intertwines cut U h,physical_kernel cut U h,physical_reference N⟩

end
end Paper.Occupied
