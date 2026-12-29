import XuGap.ActualStationaryOpenAliasMajorant948

/-! Original single-box (j=1) open-end alias price. The slowly
decaying four harmonic factors are summable ONLY with the additional
(1+|l|) pole denominator in Ends(7). This explicit p-series
majorant retains all actual centered aliases without L-dependent mass. -/
noncomputable section
namespace XuGap.ActualStationarySingleBoxAlias948
open scoped BigOperators
open XuGap.ActualStationaryOpenAliasMajorant948

def decay5 (x:ℤ):ℝ:=1/(1+|(x:ℝ)|)^(5/4:ℝ)
theorem decay5_nonneg (x:ℤ):0≤decay5 x:=by unfold decay5;positivity
theorem decay5_summable : Summable decay5 := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h:Summable (fun n:ℕ=>1/(1+(n:ℝ))^(5/4:ℝ)):=by
    have hh:=(Real.summable_one_div_nat_add_rpow 1 (5/4)).mpr (by norm_num)
    simpa [abs_of_nonneg (by positivity:0≤(↑(_ :ℕ):ℝ)+1),add_comm] using hh
  constructor <;> simpa [decay5] using h

theorem product5_summable (d:ℕ):Summable (fun r:Fin d→ℤ=>∏ i,decay5 (r i)):=by
  induction d with
  | zero=>
    letI:Fintype (Fin 0→ℤ):=Fintype.ofSubsingleton (fun i=>Fin.elim0 i)
    exact (hasSum_fintype _).summable
  | succ d ih=>
    have h:=decay5_summable.mul_of_nonneg ih decay5_nonneg (fun _=>Finset.prod_nonneg (fun _ _=>decay5_nonneg _))
    have h2:Summable ((fun p:ℤ×(Fin d→ℤ)=>decay5 p.1*(∏ i:Fin d,decay5 (p.2 i))) ∘ coordEquiv d):=((coordEquiv d).summable_iff).mpr h
    refine h2.congr ?_
    intro r
    change decay5 (r 0)*(∏ i:Fin d,decay5 (r i.succ))=∏ i:Fin (d+1),decay5 (r i)
    rw [Fin.prod_univ_succ]

theorem alias_quarter (r:Fin 4→ℤ): (aliasProd r)^(1/4:ℝ)≤1+aliasDist r:=by
  have hd:0≤aliasDist r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  unfold aliasProd
  rw [←Real.finset_prod_rpow _ _ (fun i _=>by positivity)]
  calc
    _≤∏ _i:Fin 4,(1+aliasDist r)^(1/4:ℝ):=by
      apply Finset.prod_le_prod
      · intro i _
        positivity
      · intro i _
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        have h:|(r i:ℝ)|≤aliasDist r:=Finset.single_le_sum (f:=fun j:Fin 4=>|(r j:ℝ)|) (fun j _=>abs_nonneg _) (Finset.mem_univ i)
        linarith
    _=_:=by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.rpow_natCast,←Real.rpow_mul (by positivity:0≤1+aliasDist r)]
      norm_num

theorem single_box_alias_majorant (r:Fin 4→ℤ):
    1/((1+aliasDist r)*aliasProd r)≤∏ i,decay5 (r i):=by
  have hd:0≤aliasDist r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hp:0<aliasProd r:=lt_of_lt_of_le (by positivity:0<1+aliasDist r) (aliasProd_ge r)
  have hmul:(aliasProd r)^(5/4:ℝ)≤(1+aliasDist r)*aliasProd r:=by
    rw [show (5/4:ℝ)=1/4+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (alias_quarter r) hp.le
  calc
    _≤1/(aliasProd r)^(5/4:ℝ):=div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hp _) hmul
    _=_:=by
      unfold aliasProd decay5
      rw [←Real.finset_prod_rpow _ _ (fun i _=>by positivity)]
      rw [Finset.prod_div_distrib]
      simp

def boxAliasMass :ℝ:=∑' r:Fin 4→ℤ,∏ i,decay5 (r i)
theorem box_alias_bound {E:Type*}[NormedAddCommGroup E]
    (S:Finset (Fin 4→ℤ)) (f:(Fin 4→ℤ)→E) (K:ℝ)(hK:0≤K)
    (h:∀ r∈S,‖f r‖≤K*(1/((1+aliasDist r)*aliasProd r))):
    ∑ r∈S,‖f r‖≤K*boxAliasMass:=by
  have hh:∑ r∈S,‖f r‖≤∑ r∈S,K*(∏ i,decay5 (r i)):=Finset.sum_le_sum
    (fun r hr=>(h r hr).trans (mul_le_mul_of_nonneg_left (single_box_alias_majorant r) hK))
  rw [←Finset.mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((product5_summable 4).sum_le_tsum S
    (fun r _=>Finset.prod_nonneg (fun _ _=>decay5_nonneg _))) hK)

end XuGap.ActualStationarySingleBoxAlias948
end
#print axioms XuGap.ActualStationarySingleBoxAlias948.decay5_summable
#print axioms XuGap.ActualStationarySingleBoxAlias948.product5_summable
#print axioms XuGap.ActualStationarySingleBoxAlias948.alias_quarter
#print axioms XuGap.ActualStationarySingleBoxAlias948.single_box_alias_majorant
#print axioms XuGap.ActualStationarySingleBoxAlias948.box_alias_bound
