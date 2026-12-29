import XuGap.OriginalShortSeedWalkCount851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {L:Type*}[Fintype L]
/-- Original (12.10) actual typed seed connected-region count at one
hit site, m≥1. Each whole compulsory product receives its seed
exponential just once per distinct typed seed. Fixed local
ancillary cover/derivative factors already paid from that rate. -/
theorem originalShortSeedHitSeries851
    (m:L→ℕ)(hm:∀ l,0<m l)(w:L→ℝ)(A D q:ℝ)
    (hA:0≤A)(hq:0≤q)(hq1:q<1)
    (hCount:∀ n,((Finset.univ.filter (fun l=>m l=n+1)).card:ℝ)≤A*(D^2)^(n+1))
    (c:ℝ)(hRate:q=D^2*Real.exp (-c))
    (hW:∀ l,w l≤Real.exp (-c*(m l:ℝ))):
    ∑ l,w l≤A*q/(1-q):=by
  classical
  let k:=fun l=>m l-1
  let S:=Finset.univ.image k
  have hk(l:L):m l=k l+1:=by have h:=hm l;dsimp [k];omega
  have hmaps:Finset.univ.toSet.MapsTo k S.toSet:=fun l _=>Finset.mem_image_of_mem _ (Finset.mem_univ l)
  rw [←Finset.sum_fiberwise_of_maps_to hmaps]
  have hf (n:ℕ):Finset.univ.filter (fun l=>k l=n)=Finset.univ.filter (fun l=>m l=n+1):=by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hk l]
    omega
  have hpart (n:ℕ):(∑ l∈Finset.univ.filter (fun l=>k l=n),w l)≤A*q^(n+1):=by
    rw [hf]
    calc
      _≤∑ l∈Finset.univ.filter (fun l=>m l=n+1),Real.exp (-c*((n+1:ℕ):ℝ)):=by
        apply Finset.sum_le_sum
        intro l hl
        exact (hW l).trans_eq (by rw [(Finset.mem_filter.mp hl).2])
      _= ((Finset.univ.filter (fun l=>m l=n+1)).card:ℝ)*Real.exp (-c*((n+1:ℕ):ℝ)):=by
        simp [nsmul_eq_mul]
      _≤A*(D^2)^(n+1)*Real.exp (-c*((n+1:ℕ):ℝ)):=
        mul_le_mul_of_nonneg_right (hCount n) (Real.exp_nonneg _)
      _=_:=by rw [hRate,mul_pow,show -c*((n+1:ℕ):ℝ)=((n+1:ℕ):ℝ)*(-c) by ring,
          Real.exp_nat_mul,mul_assoc]
  have hs:Summable (fun n:ℕ=>A*q^(n+1)):=by
    simp_rw [pow_succ,←mul_assoc]
    exact (summable_geometric_of_lt_one hq hq1).mul_left A |>.mul_right q
  calc
    _≤∑ n∈S,A*q^(n+1):=Finset.sum_le_sum fun n _=>hpart n
    _≤∑' n,A*q^(n+1):=hs.sum_le_tsum S fun n _=>mul_nonneg hA (pow_nonneg hq _)
    _=_:=by simp_rw [pow_succ,←mul_assoc];rw [tsum_mul_right,tsum_mul_left,
        tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv];ring
#print axioms originalShortSeedHitSeries851
end
end XuGap.NativeSchwartz
