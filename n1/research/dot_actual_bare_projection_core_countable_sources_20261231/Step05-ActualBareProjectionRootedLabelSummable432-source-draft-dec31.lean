import Step05ActualBareProjectionFixedPriceSummable432
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Exact dependent countable reindex of actual bare nonidentity
projection row labels into outer n and finite residual/route roster.
This is summability over genuine physical keys, not of the already
signed matrix. All source coefficient/read/weight encoder theorems
are retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

abbrev ActualBareFixedRowKey432 (N:ℕ+)(n:ℕ):=
  Σ r:Fin actualBareSignBlockLength,Σ l:SpinSite N,Σ m:SpinSite N,Σ j:SpinSite N,
    ActualBarePowerLabel432 N n l m×ActualBarePowerLabel432 N r.val m j

noncomputable instance actualBareFixedRowKeyFinite432 (n:ℕ):
    Fintype (ActualBareFixedRowKey432 N n):=by
  unfold ActualBareFixedRowKey432
  infer_instance

def actualBareProjectionRootedNonidentityEquiv432 (i:SpinSite N):
    (Σ n:ℕ,ActualBareFixedRowKey432 N n)≃(Σ j:SpinSite N,ActualBareNonIdentityLabel432 N i j) where
  toFun:=fun ⟨n,r,l,m,j,d,t⟩=>⟨j,⟨l,n,r,m,d,t⟩⟩
  invFun:=fun ⟨j,l,n,r,m,d,t⟩=>⟨n,r,l,m,j,d,t⟩
  left_inv:=by rintro ⟨n,r,l,m,j,d,t⟩;rfl
  right_inv:=by rintro ⟨j,l,n,r,m,d,t⟩;rfl

def actualBareProjectionRootedNonidentityPrice432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (i:SpinSite N)(p:Σ j:SpinSite N,ActualBareNonIdentityLabel432 N i j):ℝ:=
  actualBareProjectionLabelWeight432 stride a i p.1 (.inr p.2)*
    ‖actualBareProjectionLabelValue432 V i p.1 (.inr p.2)‖

def actualBareProjectionFixedRowKeyPrice432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (i:SpinSite N)(n:ℕ)(p:ActualBareFixedRowKey432 N n):ℝ:=
  actualBareProjectionRootedNonidentityPrice432 V stride a i
    (actualBareProjectionRootedNonidentityEquiv432 i ⟨n,p⟩)

theorem actualBareProjectionFixedRowKeyPriceSum432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (i:SpinSite N)(n:ℕ):
    (∑p:ActualBareFixedRowKey432 N n,actualBareProjectionFixedRowKeyPrice432 V stride a i n p)=
      ∑r:Fin actualBareSignBlockLength,actualBareProjectionFixedPriceRow432 V stride a i n r:=by
  simp only [ActualBareFixedRowKey432,Fintype.sum_sigma,Fintype.sum_prod_type,
    actualBareProjectionFixedRowKeyPrice432,actualBareProjectionRootedNonidentityPrice432,
    actualBareProjectionRootedNonidentityEquiv432,actualBareProjectionFixedPriceRow432]

theorem actualBareProjectionRootedNonidentitySummable432
    (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)(i:SpinSite N)
    (h d t:ℝ)(hh:0≤h)(hd:0≤d)(hd1:d<1)(ht:0≤t)
    (hH:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 1 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖≤h)
    (hD:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 (2*actualBareSignBlockLength) stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower actualBareSignBlockLength V) i j‖≤d)
    (hT:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 2 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDSlack V) i j‖≤t):
    Summable (actualBareProjectionRootedNonidentityPrice432 V stride a i):=by
  classical
  let f:=fun p:Σ n:ℕ,ActualBareFixedRowKey432 N n=>
    actualBareProjectionFixedRowKeyPrice432 V stride a i p.1 p.2
  have hf:∀p,0≤f p:=by
    intro p
    rcases p with ⟨n,r,l,m,j,p,q⟩
    unfold f actualBareProjectionFixedRowKeyPrice432 actualBareProjectionRootedNonidentityPrice432
      actualBareProjectionRootedNonidentityEquiv432 actualBareProjectionLabelWeight432 actualBareHullWeight432
    positivity
  have houter:Summable (fun n:ℕ=>∑'p:ActualBareFixedRowKey432 N n, f ⟨n,p⟩):=by
    have hg:Summable (fun n:ℕ=>d^n):=summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hd] using hd1)
    let K:ℝ:=(1/32:ℝ)*h*(∑r:Fin actualBareSignBlockLength,t^r.val)
    apply Summable.of_nonneg_of_le (f:=fun n=>K*d^n)
    · intro n
      exact tsum_nonneg (fun p=>hf ⟨n,p⟩)
    · intro n
      rw [tsum_fintype]
      change ∑p:ActualBareFixedRowKey432 N n,actualBareProjectionFixedRowKeyPrice432 V stride a i n p≤_
      rw [actualBareProjectionFixedRowKeyPriceSum432]
      calc
        _≤∑r:Fin actualBareSignBlockLength,(1/32:ℝ)*h*d^n*t^r.val:=
          Finset.sum_le_sum (fun r _=>actualBareProjectionFixedPriceRow_cap432 V stride a i n r
            h d t hh hd ht hH hD hT)
        _=_:=by unfold K;rw [←Finset.mul_sum];ring
    · exact hg.mul_left K
  have hsum:Summable f:=(summable_sigma_of_nonneg hf).mpr
    ⟨fun n=>summable_fintype _,houter⟩
  exact (actualBareProjectionRootedNonidentityEquiv432 i).summable_iff.mp hsum

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareProjectionRootedNonidentitySummable432
