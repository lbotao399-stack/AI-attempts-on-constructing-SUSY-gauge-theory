import ActualOrdinaryEllCoverGeomCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
def actualA0FixedLiftMass432(η:ℝ):ℝ:=
  ∑'z:LiftVector,Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))

theorem actualA0FixedLiftMassSummable432(η:ℝ)(hη:0<η):
    Summable (fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-η))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
  convert h using 1
  funext z
  rw [←Real.exp_nat_mul]
  congr 1
  ring

theorem actualA0FixedSignedGeoReal432(q:ℝ)(hq:0≤q)(hq1:q<1):
    (∑'n:ℤ,q^n.natAbs)=(1+q)/(1-q):=by
  rw [←tsum_nat_add_neg_add_one (actualSummableSignedGeom432 q hq hq1)]
  have he:∀n:ℕ,q^((n:ℤ).natAbs)+q^(-((n:ℤ)+1)).natAbs=(1+q)*q^n:=by
    intro n
    rw [Int.natAbs_neg,←Int.natCast_succ,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ]
    ring
  simp_rw [he]
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv]

theorem actualA0FixedLiftGeoReal432(q:ℝ)(hq:0≤q)(hq1:q<1):
    (∑'z:LiftVector,q^actualOrdinaryEllCoverLength432 z)=((1+q)/(1-q))^4:=by
  let f:ℤ→ℝ:=fun n=>q^n.natAbs
  have hf:Summable f:=actualSummableSignedGeom432 q hq hq1
  have hf0:0≤f:=fun _=>pow_nonneg hq _
  let f2:ℤ×ℤ→ℝ:=fun p=>f p.1*f p.2
  let f3:ℤ×ℤ×ℤ→ℝ:=fun p=>f p.1*f2 p.2
  let f4:ℤ×ℤ×ℤ×ℤ→ℝ:=fun p=>f p.1*f3 p.2
  have h2:Summable f2:=actualSummableNonnegativeProduct432 f f hf hf hf0 hf0
  have h3:Summable f3:=actualSummableNonnegativeProduct432 f f2 hf h2 hf0
    (fun p=>mul_nonneg (hf0 _) (hf0 _))
  have h4:Summable f4:=actualSummableNonnegativeProduct432 f f3 hf h3 hf0
    (fun p=>mul_nonneg (hf0 _) (mul_nonneg (hf0 _) (hf0 _)))
  have h2eq:(∑'p,f2 p)=(∑'n,f n)*(∑'n,f n):=(hf.tsum_mul_tsum hf h2).symm
  have h3eq:(∑'p,f3 p)=(∑'n,f n)*(∑'p,f2 p):=(hf.tsum_mul_tsum h2 h3).symm
  have h4eq:(∑'p,f4 p)=(∑'n,f n)*(∑'p,f3 p):=(hf.tsum_mul_tsum h3 h4).symm
  rw [←actualOrdinaryEllLiftEquiv432.symm.tsum_eq]
  have he:∀p:ℤ×ℤ×ℤ×ℤ,q^actualOrdinaryEllCoverLength432
      (actualOrdinaryEllLiftEquiv432.symm p)=f4 p:=by
    intro p
    simp [actualOrdinaryEllLiftEquiv432,actualOrdinaryEllCoverLength432,Fin.sum_univ_four,
      pow_add,f,f2,f3,f4,mul_assoc]
  simp_rw [he,h4eq,h3eq,h2eq]
  unfold f
  rw [actualA0FixedSignedGeoReal432 q hq hq1]
  ring

theorem actualA0FixedLiftMassExact432(η:ℝ)(hη:0<η):
    actualA0FixedLiftMass432 η=
      ((1+Real.exp (-η))/(1-Real.exp (-η)))^4:=by
  unfold actualA0FixedLiftMass432
  have he:∀z:LiftVector,Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))=
      (Real.exp (-η))^actualOrdinaryEllCoverLength432 z:=by
    intro z
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  exact actualA0FixedLiftGeoReal432 _ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0FixedLiftMassExact432
