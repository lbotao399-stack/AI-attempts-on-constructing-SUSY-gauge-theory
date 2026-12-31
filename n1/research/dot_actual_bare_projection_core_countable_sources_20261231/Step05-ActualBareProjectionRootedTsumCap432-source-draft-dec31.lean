import Step05ActualBareProjectionCoreRateSummable432
import Mathlib.Tactic

/-! Exact full countable actual projection root positive budget:
finite Unit branch plus genuine nonidentity n,r series, with one
original binomial bound and full literal hull weights. Native
source-only, no changed physical path law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}{Read:Type}

theorem actualBareProjectionRootedNonidentityTsumCap432
    (V:Paper.GaugeField N)(stride:ℕ)(a:ℝ)(i:SpinSite N)
    (h d t:ℝ)(hh:0≤h)(hd:0≤d)(hd1:d<1)(ht:0≤t)
    (hH:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 1 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖≤h)
    (hD:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 (2*actualBareSignBlockLength) stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower actualBareSignBlockLength V) i j‖≤d)
    (hT:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 2 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDSlack V) i j‖≤t):
    (∑'p,actualBareProjectionRootedNonidentityPrice432 V stride a i p)≤
      ((1/32:ℝ)*h*(∑r:Fin actualBareSignBlockLength,t^r.val))/(1-d):=by
  classical
  let e:=actualBareProjectionRootedNonidentityEquiv432 i
  let F:=actualBareProjectionRootedNonidentityPrice432 V stride a i
  let f:=fun p:Σ n:ℕ,ActualBareFixedRowKey432 N n=>F (e p)
  have hsum:Summable f:=e.summable_iff.mpr
    (actualBareProjectionRootedNonidentitySummable432 V stride a i h d t hh hd hd1 ht hH hD hT)
  have he:(∑'p,F p)=∑'p,f p:=(e.tsum_eq F).symm
  rw [he,hsum.tsum_sigma]
  let K:ℝ:=(1/32:ℝ)*h*(∑r:Fin actualBareSignBlockLength,t^r.val)
  have hg:Summable (fun n:ℕ=>d^n):=summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hd] using hd1)
  have hf:Summable (fun n:ℕ=>∑'p:ActualBareFixedRowKey432 N n,f ⟨n,p⟩):=hsum.sigma
  have hM:Summable (fun n:ℕ=>K*d^n):=hg.mul_left K
  have hb:∀n:ℕ,(∑'p:ActualBareFixedRowKey432 N n,f ⟨n,p⟩)≤K*d^n:=by
    intro n
    rw [tsum_fintype]
    change ∑p:ActualBareFixedRowKey432 N n,actualBareProjectionFixedRowKeyPrice432 V stride a i n p≤_
    rw [actualBareProjectionFixedRowKeyPriceSum432]
    calc
      _≤∑r:Fin actualBareSignBlockLength,(1/32:ℝ)*h*d^n*t^r.val:=
        Finset.sum_le_sum (fun r _=>actualBareProjectionFixedPriceRow_cap432 V stride a i n r h d t hh hd ht hH hD hT)
      _=_:=by unfold K;rw [←Finset.mul_sum];ring
  exact (hf.tsum_le_tsum hb hM).trans_eq (by
    rw [tsum_mul_left,tsum_geometric_of_lt_one hd hd1]
    unfold K
    rw [div_eq_mul_inv])

theorem actualBareProjectionBankRootedTsumCap432 (V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)(i:SpinSite N)
    (h d t:ℝ)(hh:0≤h)(hd:0≤d)(hd1:d<1)(ht:0≤t)
    (hH:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 1 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖≤h)
    (hD:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 (2*actualBareSignBlockLength) stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower actualBareSignBlockLength V) i j‖≤d)
    (hT:∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 2 stride a*
      ‖actualBareEncoderSpinBlock432 (actualBareMIDSlack V) i j‖≤t):
    (∑'p,actualBareProjectionBankRootedPrice432 V readMap stride a i p)≤
      1/2+((1/32:ℝ)*h*(∑r:Fin actualBareSignBlockLength,t^r.val))/(1-d):=by
  classical
  let e:=actualBareProjectionRootedEncoderEquiv432 V readMap stride a i
  let e' := actualBareProjectionRootedFullEquiv432 i
  let F:=actualBareProjectionBankRootedPrice432 V readMap stride a i
  let G:=actualBareProjectionRootedFullPrice432 V stride a i
  have he:(∑'p,F p)=∑'p,G p:=by
    rw [←e.tsum_eq F]
    apply tsum_congr
    intro p
    exact actualBareProjectionBankRootedPriceEncode432 V readMap stride a i p
  let g:=fun p=>G (e' p)
  have he':(∑'p,G p)=∑'p,g p:=(e'.tsum_eq G).symm
  have hleft:Summable (g∘Sum.inl):=summable_fintype _
  have hright:Summable (g∘Sum.inr):=
    actualBareProjectionRootedNonidentitySummable432 V stride a i h d t hh hd hd1 ht hH hD hT
  have hsplit:(∑'p,g p)=(∑'p,g (.inl p))+(∑'p,g (.inr p)):=hleft.tsum_sum hright
  rw [he,he',hsplit]
  have hid:(∑'p,g (.inl p))=1/2:=by
    rw [tsum_fintype,Fintype.sum_prod_type]
    simp only [g,G,e',actualBareProjectionRootedFullEquiv432,
      actualBareProjectionRootedFullPrice432,actualBareProjectionLabelValue432,
      actualBareProjectionLabelWeight432,one_mul,norm_smul]
    simp [Finset.sum_ite_eq,Finset.sum_ite_irrel]
  rw [hid]
  apply add_le_add_left
  exact actualBareProjectionRootedNonidentityTsumCap432 V stride a i h d t hh hd hd1 ht hH hD hT

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareProjectionBankRootedTsumCap432
