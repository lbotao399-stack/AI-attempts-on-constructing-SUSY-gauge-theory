import YM.CF.Floe.Meat
import Mathlib.Data.Nat.Choose.Bounds
/-! Source candidate: exact whole native connected support series.
Not strictly replayed; no gate credit. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Floe
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators Topology Kronecker
open Filter NormedSpace Function Lattice Lat SU Fock Phase Cube Tenant Branch Drapes Metric Finset
open LedgerP Tour Enters
attribute [local instance] opCStarAlgebra

def congruenceCoeff (k:ℕ):ℝ :=
  ((Nat.choose (2*(k/2)) (k/2):ℕ):ℝ) / 4^(k/2)

lemma congruenceCoeff_norm (k:ℕ):‖congruenceCoeff k‖≤1:=by
  have hn:0≤congruenceCoeff k:=by unfold congruenceCoeff; positivity
  rw [Real.norm_of_nonneg hn]
  unfold congruenceCoeff
  apply (div_le_iff₀ (show 0<(4:ℝ)^(k/2) by positivity)).2
  rw [one_mul,show (4:ℝ)^(k/2)=2^(2*(k/2)) by rw [pow_mul];norm_num]
  exact_mod_cast Nat.choose_le_two_pow (2*(k/2)) (k/2)

def heatPowerSeries(T:ℕ)(d:ℕ→ℝ):pMat :=
  fun i z=>∑' k:ℕ,d k • (xD^(2*T*(k+1))) i z

/-- Uniform exponentially small price on the original certS domain.
Use drift on each exact full power directly, not repeated rooted products. -/
lemma heatPowerSeries_cert:
    ∃ a b C r:ℝ,0<a∧0<b∧0<C∧0<r∧r<1∧
    ∀ T:ℕ,1≤T→∀ d:ℕ→ℝ,(∀ k,‖d k‖≤1)→
      certS (heatPowerSeries T d) true true a b
        (C*r^(2*T)/(1-r^(2*T))) := by
  obtain ⟨a,b,C,r,ha,hb,hC,hr,hr1,H⟩:=drift
  refine ⟨a,b,C,r,ha,hb,hC,hr,hr1,fun T hT d hd i=>?_⟩
  let q:ℝ:=r^(2*T)
  have hq:0≤q:=by unfold q;positivity
  have hq1:q<1:=pow_lt_one₀ hr.le hr1 (by omega)
  let p(k:ℕ):ℝ:=(C*q)*q^k
  have hs:Summable p:=(summable_geometric_of_lt_one hq hq1).mul_left _
  have hu(k:ℕ): C*r^(2*T*(k+1))=p k:=by unfold p q; rw [pow_mul,pow_succ]; ring
  have hcert(k:ℕ): Crown (badge _) (tag true i.1 b) (tag true i.1 b) a (p k)
       (fun z=>d k • (xD^(2*T*(k+1))) i z.val):=by
    apply (scaledT (H (2*T*(k+1))) (d k) i).books
    rw [←hu]
    exact mul_le_of_le_one_left (by positivity) (hd k)
  have hsum: (∑' k,p k)=C*q/(1-q):=by
    unfold p
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv]
  have HC:=Crown.tsK p hcert ha.le hs
  rw [hsum] at HC
  exact HC

abbrev heatBsmall(T:ℕ):pMat:=heatPowerSeries T (fun k=>congruenceCoeff (k+1))
abbrev heatLogMinus(T:ℕ):pMat:=heatPowerSeries T (fun k=>-1/((k:ℝ)+1))
lemma heatLogCoeff_norm(k:ℕ):‖(-1:ℝ)/((k:ℝ)+1)‖≤1:=by
  rw [norm_div,Real.norm_of_nonneg (by positivity : (0:ℝ)≤(k:ℝ)+1),norm_neg,norm_one]
  apply (div_le_iff₀ (by positivity)).2
  simp
end YM.CF.Floe
