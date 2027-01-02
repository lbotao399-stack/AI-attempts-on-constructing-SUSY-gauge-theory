import ActualHeatCongruenceCrown
/-! Candidate exact local supported series for the new full even source.
The Neumann inverse is near identity and is not a physical propagator.
Source-level only; no strict native replay. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace YM.CF.Floe
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators Topology Kronecker
open Filter NormedSpace Function Lattice Lat SU Fock Phase Cube Tenant Branch Drapes Metric Finset
open LedgerP Tour Enters
attribute [local instance] opCStarAlgebra
variable {M C J:pMat} {a b ε K J0:ℝ}

def closedMassSeries (M C:pMat):pMat :=
  fun i x=> ∑' k:ℕ, ((-1:ℂ)^(k+1)) •
    (M i x * (C i x * M i x)^k)

def closedMassTraceMatrix (M C:pMat):pMat :=
  fun i x=> ∑' k:ℕ, (((-1:ℂ)^k)/((2*(k+1):ℕ):ℂ)) •
    ((M i x * C i x)^(k+1))

lemma closedMassSeries_cert
    (hm:certS M false true a b ε)(hk:certS C true false a b K)
    (ha:0≤a)(he:0≤ε)(hK:0≤K)(small:4*K*ε<1) :
    certS (closedMassSeries M C) false true a b
      (2*ε*Real.exp a/(1-4*K*ε)) := by
  intro i
  let q:ℝ:=4*K*ε
  have hq:0≤q:=by unfold q; positivity
  have hs:Summable (fun k:ℕ=> (2*ε*Real.exp a)*q^k):=
    (summable_geometric_of_lt_one hq small).mul_left _
  let f(k:ℕ)(x:Kelp i.1 b):Op (Model i.1) :=
    ((-1:ℂ)^(k+1)) • (M i x.val*(C i x.val*M i x.val)^k)
  have hf(k:ℕ):
      Crown (badge _) (tag false i.1 b) (tag true i.1 b) a
        (2*ε*Real.exp a*q^k) (f k) := by
    have H:=((hm i).product (((hk i).product (hm i) ha).powers ha k) ha).scale
      ((-1:ℂ)^(k+1))
    apply H.books
    simp only [norm_pow,norm_neg,norm_one,one_pow,one_mul]
    unfold q
    rw [show 2*(2*(K*ε))=4*K*ε by ring]
    have heq:2*(ε*(Real.exp a*(4*K*ε)^k))=2*ε*Real.exp a*(4*K*ε)^k:=by ring
    rw [heq]
  have hc:=Crown.tsK (fun k:ℕ=> (2*ε*Real.exp a)*q^k) hf ha hs
  rw [show (∑' k:ℕ,(2*ε*Real.exp a)*q^k)=
        2*ε*Real.exp a/(1-4*K*ε) by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hq small]
      unfold q
      rw [div_eq_mul_inv]] at hc
  exact hc

/-- Trace log before the actual Ton.seeP collection. -/
lemma closedMassTrace_cert
    (hm:certS M false true a b ε)(hk:certS C true false a b K)
    (ha:0≤a)(he:0≤ε)(hK:0≤K)(small:4*K*ε<1) :
    certS (closedMassTraceMatrix M C) false false a b
      (Real.exp a*(4*K*ε)/(1-4*K*ε)) := by
  intro i
  let q:ℝ:=4*K*ε
  have hq:0≤q:=by unfold q; positivity
  have hs:Summable (fun k:ℕ=>(Real.exp a*q)*q^k):=
    (summable_geometric_of_lt_one hq small).mul_left _
  let f(k:ℕ)(x:Kelp i.1 b):Op (Model i.1) :=
    (((-1:ℂ)^k)/((2*(k+1):ℕ):ℂ)) • ((M i x.val*C i x.val)^(k+1))
  have hf(k:ℕ):
      Crown (badge _) (tag false i.1 b) (tag false i.1 b) a
        (Real.exp a*q*q^k) (f k) := by
    have H:=(((hm i).product (hk i) ha).powers ha (k+1)).scale
      (((-1:ℂ)^k)/((2*(k+1):ℕ):ℂ))
    apply H.books
    have hcoef : ‖(((-1:ℂ)^k)/((2*(k+1):ℕ):ℂ))‖≤1 := by
      rw [norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 1≤2*(k+1))
    apply (mul_le_of_le_one_left (by positivity) hcoef).trans
    rw [show 2*(2*(ε*K))=q by unfold q;ring,pow_succ]
    exact le_of_eq (by ring)
  have hc:=Crown.tsK (fun k:ℕ=>(Real.exp a*q)*q^k) hf ha hs
  rw [show (∑' k:ℕ,(Real.exp a*q)*q^k)=
      Real.exp a*(4*K*ε)/(1-4*K*ε) by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hq small]
      unfold q
      rw [div_eq_mul_inv]] at hc
  exact hc

/-- Actual three Linen blocks of Eᵀ Z E, E=[I,J]. -/
lemma closedMassBlocks_cert {Z:pMat}{z:ℝ}
    (hz:certS Z false true a b z)(hj:certS J true false a b J0)
    (ha:0≤a) :
    certS Z false true a b z ∧
    certS (fun i x=>Z i x*J i x) false false a b (2*(z*J0)) ∧
    certS (fun i x=>(J i x)ᵀ*Z i x*J i x) true false a b
      (2*(2*(J0*z)*J0)) := by
  exact ⟨hz,fun i=>(hz i).product (hj i) ha,
    fun i=>(((mutA hj) i).product (hz i) ha).product (hj i) ha⟩

end YM.CF.Floe
