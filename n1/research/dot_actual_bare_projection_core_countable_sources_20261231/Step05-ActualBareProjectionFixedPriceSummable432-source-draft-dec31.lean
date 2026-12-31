import Step05ActualBarePowerLabelRowCol432
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Literal actual grouped bare projection fixed (n,r) path price and
geometric majorant. Every actual intermediate spin/site and both power
labels retained by the existing encoder. Countable outer n summability
is on this original nonnegative full path majorant. Source draft. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper Step17Source.Occupied.HardTwo YM.CF
open Matrix
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

theorem actualBareProjectionLabelTermMajor432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (i j:SpinSite N)(q:ActualBareNonIdentityLabel432 N i j):
    actualBareProjectionLabelWeight432 stride a i j (.inr q)*
      ‖actualBareProjectionLabelValue432 V i j (.inr q)‖≤
      (1/32:ℝ)*(actualBareHullWeight432 1 stride a*
        ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i q.afterH‖)*
      ((actualBareHullWeight432 (2*actualBareSignBlockLength) stride a)^q.n*
        ‖actualBarePowerLabelValue432 (actualBareMIDCappedPower actualBareSignBlockLength V)
          q.n q.afterH q.afterD q.d‖)*
      ((actualBareHullWeight432 2 stride a)^q.r.val*
        ‖actualBarePowerLabelValue432 (actualBareMIDSlack V)
          q.r.val q.afterD j q.t‖):=by
  unfold actualBareProjectionLabelValue432 actualBareProjectionLabelWeight432
  simp only [norm_smul,norm_one,one_mul,Complex.norm_real]
  let H:=actualBareEncoderSpinBlock432 (actualBareMIDH V) i q.afterH
  let D:=actualBarePowerLabelValue432 (actualBareMIDCappedPower actualBareSignBlockLength V)
    q.n q.afterH q.afterD q.d
  let T:=actualBarePowerLabelValue432 (actualBareMIDSlack V) q.r.val q.afterD j q.t
  have hprod:‖H*(D*T)‖≤‖H‖*(‖D‖*‖T‖):=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  have hbin:‖(SignScalar.c (q.n*actualBareSignBlockLength+q.r.val):ℂ)‖≤1:=by
    rw [Complex.norm_real];exact SignScalar.c_norm _
  have hscalar:‖(1/2:ℂ)‖*‖(1/16:ℂ)‖=1/32:=by norm_num
  have hmat:‖H*((SignScalar.c (q.n*actualBareSignBlockLength+q.r.val):ℂ) • (D*T))‖≤
      ‖H‖*(‖D‖*‖T‖):=by
    rw [Matrix.mul_smul,norm_smul]
    exact (mul_le_mul hbin hprod (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  change actualBareHullWeight432 1 stride a*
    ((actualBareHullWeight432 (2*actualBareSignBlockLength) stride a)^q.n*
      (actualBareHullWeight432 2 stride a)^q.r.val)*
      (‖(1/2:ℂ)‖*(‖(1/16:ℂ)‖*
      ‖H*((SignScalar.c (q.n*actualBareSignBlockLength+q.r.val):ℂ) • (D*T))‖))≤_
  rw [←mul_assoc,hscalar]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmat (by norm_num : (0:ℝ)≤1/32))
    (by unfold actualBareHullWeight432;positivity)).trans_eq (by ring)

/-- Fixed actual n and residual r, finite sum of every original keyed
nonidentity coefficient, not an estimate of a signed projection row. -/
def actualBareProjectionFixedPriceRow432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (i:SpinSite N)(n:ℕ)(r:Fin actualBareSignBlockLength):ℝ:=
  ∑l:SpinSite N,∑m:SpinSite N,∑j:SpinSite N,
  ∑d:ActualBarePowerLabel432 N n l m,∑t:ActualBarePowerLabel432 N r.val m j,
    actualBareProjectionLabelWeight432 stride a i j (.inr ⟨l,n,r,m,d,t⟩)*
       ‖actualBareProjectionLabelValue432 V i j (.inr ⟨l,n,r,m,d,t⟩)‖

theorem actualBareProjectionFixedPriceRow_cap432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (i:SpinSite N)(n:ℕ)(r:Fin actualBareSignBlockLength)
    (h d t:ℝ)(hh:0≤h)(hd:0≤d)(ht:0≤t)
    (hH:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 1 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖≤h)
    (hD:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 (2*actualBareSignBlockLength) stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower actualBareSignBlockLength V) i j‖≤d)
    (hT:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 2 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDSlack V) i j‖≤t):
    actualBareProjectionFixedPriceRow432 V stride a i n r≤(1/32:ℝ)*h*d^n*t^r.val:=by
  classical
  let H:=fun i j:SpinSite N=>actualBareHullWeight432 1 stride a*
    ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖
  let D:=fun i j (p:ActualBarePowerLabel432 N n i j)=>
    (actualBareHullWeight432 (2*actualBareSignBlockLength) stride a)^n*
      ‖actualBarePowerLabelValue432 (actualBareMIDCappedPower actualBareSignBlockLength V) n i j p‖
  let T:=fun i j (p:ActualBarePowerLabel432 N r.val i j)=>
    (actualBareHullWeight432 2 stride a)^r.val*
      ‖actualBarePowerLabelValue432 (actualBareMIDSlack V) r.val i j p‖
  have hH0:∀i j,0≤H i j:=by intro i j;dsimp [H,actualBareHullWeight432];positivity
  have hD0:∀i j p,0≤D i j p:=by intro i j p;dsimp [D,actualBareHullWeight432];positivity
  have hT0:∀i j p,0≤T i j p:=by intro i j p;dsimp [T,actualBareHullWeight432];positivity
  have hDb:∀l:SpinSite N,∑m:SpinSite N,∑p:ActualBarePowerLabel432 N n l m,D l m p≤d^n:=
    actualBarePowerLabelRow432 _ _ d (by unfold actualBareHullWeight432;positivity) hd hD n
  have hTb:∀m:SpinSite N,∑j:SpinSite N,∑p:ActualBarePowerLabel432 N r.val m j,T m j p≤t^r.val:=
    actualBarePowerLabelRow432 _ _ t (by unfold actualBareHullWeight432;positivity) ht hT r.val
  unfold actualBareProjectionFixedPriceRow432
  calc
    _≤∑l:SpinSite N,∑m:SpinSite N,∑j:SpinSite N,
      ∑p:ActualBarePowerLabel432 N n l m,∑q:ActualBarePowerLabel432 N r.val m j,
        (1/32:ℝ)*H i l*D l m p*T m j q:=
      Finset.sum_le_sum fun l _=>Finset.sum_le_sum fun m _=>Finset.sum_le_sum fun j _=>
        Finset.sum_le_sum fun p _=>Finset.sum_le_sum fun q _=>
          actualBareProjectionLabelTermMajor432 V stride a i j ⟨l,n,r,m,p,q⟩
    _=∑l:SpinSite N,(1/32:ℝ)*H i l*(∑m:SpinSite N,
       (∑p:ActualBarePowerLabel432 N n l m,D l m p)*
       (∑j:SpinSite N,∑q:ActualBarePowerLabel432 N r.val m j,T m j q)):=by
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
    _≤∑l:SpinSite N,(1/32:ℝ)*H i l*(d^n*t^r.val):=by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (hH0 i l))
      calc
        _≤∑m:SpinSite N,(∑p:ActualBarePowerLabel432 N n l m,D l m p)*t^r.val:=
          Finset.sum_le_sum fun m _=>mul_le_mul_of_nonneg_left (hTb m)
            (Finset.sum_nonneg (fun p _=>hD0 l m p))
        _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hDb l) (pow_nonneg ht _)
    _≤_:=by
      have hh' := hH i
      change ∑l:SpinSite N,H i l≤h at hh'
      simp_rw [mul_assoc (1/32:ℝ),←Finset.mul_sum,←Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh'
        (mul_nonneg (pow_nonneg hd _) (pow_nonneg ht _))) (by norm_num)).trans_eq (by ring)

theorem actualBareProjectionFixedPriceRowSummable432 (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)
    (i:SpinSite N)(r:Fin actualBareSignBlockLength)
    (h d t:ℝ)(hh:0≤h)(hd:0≤d)(hd1:d<1)(ht:0≤t)
    (hH:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 1 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖≤h)
    (hD:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 (2*actualBareSignBlockLength) stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower actualBareSignBlockLength V) i j‖≤d)
    (hT:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 2 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDSlack V) i j‖≤t):
    Summable (fun n:ℕ=>actualBareProjectionFixedPriceRow432 V stride a i n r):=by
  have hg:Summable (fun n:ℕ=>d^n):=summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hd] using hd1)
  apply Summable.of_nonneg_of_le
    (f:=fun n:ℕ=>(1/32:ℝ)*h*d^n*t^r.val)
  · intro n
    unfold actualBareProjectionFixedPriceRow432 actualBareProjectionLabelWeight432
    positivity
  · intro n
    exact actualBareProjectionFixedPriceRow_cap432 V stride a i n r h d t hh hd ht hH hD hT
  · exact (hg.mul_left ((1/32:ℝ)*h)).mul_right (t^r.val)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareProjectionFixedPriceRowSummable432
