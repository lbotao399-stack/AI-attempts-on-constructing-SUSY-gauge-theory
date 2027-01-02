import LiteralThermalAllSources
/-! Exact all-mass split from #3125 exterior pass + literal Gaussian
derivative. No vacuum chart, exponential inverse or mass gap.
Native candidate; not strictly replayed. -/
set_option autoImplicit false
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace
variable {n:Type*}[LinearOrder n][Fintype n]
variable {J Gamma:Op n}(g:Jᵀ= -J)
def rawMassMatrix (J Gamma:Op n)(m:ℂ):Op n:=m•(J*Gamma)
def rawMassOperator (m:ℂ):FC n:=exteriorAction g (gaussianOn (-rawMassMatrix J Gamma m))
lemma massMatrix_skew (hG:Gammaᵀ=Gamma)(hcomm:Gamma*J=J*Gamma)(m:ℂ):
    (rawMassMatrix J Gamma m)ᵀ= -rawMassMatrix J Gamma m:=by
  rw [rawMassMatrix,transpose_smul,transpose_mul,hG,g,Matrix.mul_neg,hcomm,smul_neg]
lemma rawMass_even (m:ℂ):
    subst (-1:Op n) (gaussianOn (-rawMassMatrix J Gamma m))=
      gaussianOn (-rawMassMatrix J Gamma m):=by
  rw [gaussian_subst,transpose_neg,transpose_one,Matrix.neg_mul,Matrix.one_mul,
    Matrix.mul_neg,Matrix.mul_one,neg_neg]
lemma rawMass_comm_raw (m:ℂ)(i:n):
    exteriorAction g (gen i)*rawMassOperator g m=
      rawMassOperator g m*exteriorAction g (gen i):=by
  unfold rawMassOperator
  rw [←map_mul,←map_mul]
  exact congrArg (exteriorAction g)
    (Subalgebra.mem_center_iff.mp (exp_central (form_even (-rawMassMatrix J Gamma m))) (gen i))
lemma rawMass_pass_take (hJ:J*J= -1)(hG:Gammaᵀ=Gamma)
    (hcomm:Gamma*J=J*Gamma)(m:ℂ)(i:n):
    takeF i*rawMassOperator g m=
      rawMassOperator g m*takeF i-
        m•(rawMassOperator g m*(∑ j,Gamma i j•exteriorAction g (gen j))):=by
  let M:=rawMassMatrix J Gamma m
  let G:=gaussianOn (-M)
  have hp:=pass_operator g (takeF i) (fun j=>-J i j)
    (fun j=>exterior_take g i j) G
  rw [rawMass_even (J:=J) (Gamma:=Gamma) m] at hp
  simp_rw [deriv_gaussian,slope_minus (massMatrix_skew g hG hcomm m),
    map_mul,map_sum,map_smul] at hp
  have hJG:J*M= -(m•Gamma):=by
    unfold M rawMassMatrix
    rw [Matrix.mul_smul,←Matrix.mul_assoc,hJ,Matrix.neg_mul,Matrix.one_mul,smul_neg]
  have hs:(∑ j,-J i j •
      (exteriorAction g G*(∑ k,M j k•exteriorAction g (gen k))))=
        m•(exteriorAction g G*(∑ k,Gamma i k•exteriorAction g (gen k))):=by
    simp_rw [mul_sum,Finset.smul_sum,mul_smul_comm,smul_smul]
    rw [sum_comm]
    simp_rw [←sum_smul,←Finset.sum_neg_distrib]
    have hentry(k): (∑ j,J i j*M j k)= -m*Gamma i k:=by
      have h:=Matrix.ext_iff.mp hJG i k
      simpa [Matrix.mul_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul] using h
    simp_rw [hentry,neg_mul,neg_neg,←smul_smul]
    rw [←Finset.smul_sum,←mul_sum,mul_smul_comm]
  change _=exteriorAction g G*takeF i-
    m•(exteriorAction g G*(∑ j,Gamma i j•exteriorAction g (gen j)))
  rw [hs] at hp
  rw [hp];abel

lemma massive_split_on_state (hJ:J*J= -1)(hG:Gammaᵀ=Gamma)(hcomm:Gamma*J=J*Gamma)
    (m:ℂ)(P:Op n)(v:Wave n)
    (h:∀ i,acts (takeF i) v=∑ j,P i j•acts (exteriorAction g (gen j)) v):
    ∀ i,acts (takeF i) (acts (rawMassOperator g m) v)=
      ∑ j,(P-m•Gamma) i j•acts (exteriorAction g (gen j)) (acts (rawMassOperator g m) v):=by
  intro i
  rw [←act_mul,rawMass_pass_take g hJ hG hcomm m i,
    act_sub,act_smul,act_mul,act_mul,h i]
  simp_rw [act_sum,act_smul,map_sum,map_smul,Matrix.sub_apply,
    Matrix.smul_apply,sub_smul,smul_smul,sum_sub_distrib]
  congr 1 <;> apply sum_congr rfl <;> intro j _
  all_goals rw [←act_mul,←rawMass_comm_raw g m j,act_mul]

lemma pairWave_raw_adjoint (hreal:J.map star=J)(hJ:J*J= -1)(i:n):
    acts (star (exteriorAction g (gen i))) (pairWave J)=0:=by
  rw [exterior_gen,star_add,act_add,takeF,star_star,coupleRow,star_sum,act_sum]
  simp_rw [star_smul,act_smul]
  have hr(i j):star (J i j)=J i j:=Matrix.ext_iff.mp hreal i j
  simp_rw [hr,pull g,act_sum,coupleRow,act_smul,Finset.smul_sum,smul_smul,
    sum_comm (s:=(univ:Finset n)),←sum_smul]
  have hentry(j):∑ k,J i k*J k j=-(1:Op n) i j:=by simpa [Matrix.mul_apply] using Matrix.ext_iff.mp hJ i j
  simp_rw [hentry,Matrix.neg_apply,neg_smul,sum_neg_distrib]
  rw [show (∑ j,(1:Op n) i j•acts (put j) (pairWave J))=
      acts (put i) (pairWave J) from by simp [Matrix.one_apply,ite_smul]]
  exact add_neg_cancel _
end Paper.CutComparison
