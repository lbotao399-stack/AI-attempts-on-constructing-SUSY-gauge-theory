import ActualPortThermalLocalTier432
/-! Literal source proof Moto.Peke mute_p/pupa/ion_P, adapted only
names and imports. Any original Dough degree-two coefficient of
exp(scalar-free log) equals precisely the same log coefficient.
No volume or fitted marks. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry Matrix Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {ρ:Type}[Fintype ρ][LinearOrder ρ]
local notation "Tq" => Finset ρ
variable (i j:Finset ρ)(p q: ℂ)(A B:Dough ρ)
lemma actualPortLocalMutePair432(v:Tq)(u:v.card=2)(g:Even i.card)(h:Even j.card):crumb (poke i*poke j) v=crumb (poke i) v*Pastry.mast (poke j)+crumb (poke j) v*Pastry.mast (poke i):=by
 have hx:v≠∅:=fun t=>by rw [t,card_empty] at u; omega
 have ht:(poke ∅)=(1:FC ρ):=Poly.tag_void _
 by_cases a:i=∅; · subst i; rw [ht,one_mul,←ht,Pastry.mast,Pastry.mast,Pastry.chip ∅ v, Pastry.chip ∅ ∅]; simp [hx]
 by_cases b:j=∅; · subst j; rw [ht,mul_one,←ht,Pastry.mast,Pastry.mast,Pastry.chip ∅ v,Pastry.chip ∅ ∅]; simp [hx]
 have hy: i.card+j.card>2:=by obtain ⟨l,lh⟩:=g; obtain ⟨s,sh⟩:=h; have hl:= card_pos.mpr (nonempty_iff_ne_empty.mpr a); have hs:=card_pos.mpr (nonempty_iff_ne_empty.mpr b); omega
 rw [Pastry.mast,Pastry.mast,Pastry.chip j ∅,Pastry.chip i ∅,if_neg (Ne.symm a),if_neg (Ne.symm b),mul_zero,mul_zero,zero_add]
 rw [poke,poke,Poly.tag_mul]; split; rename_i hz; swap; exact rfl
 rw [crumb_scale,show crumb ((cane ρ).tag _) v=_ from (Pastry.chip (i∪j) v),if_neg (fun p=>by apply not_lt_of_ge _ hy; rw [←card_union_of_disjoint hz, ←p,u]),mul_zero]
lemma actualPortLocalCrumbPairMul432(v:Tq)(u:v.card=2): crumb (A*B).val v= crumb A.val v *Pastry.pane B+Pastry.pane A* crumb B.val v:=by
 change crumb (A.val*B.val) v=_; let f(i:Tq):= crumb A.val i • poke i; let g(i:Tq):= crumb B.val i • poke i
 let S:Tq:= univ; let Q:= Wheat S; have ht:A.val=∑ i∈Q,f i:=(fineShape A).pin; have hx:B.val=∑ i∈Q,g i:=(fineShape B).pin
 change crumb (A.val*B.val) _= crumb A.val v*crumb B.val ∅+crumb A.val ∅*crumb B.val v; rw [ht,hx,sum_mul]; simp_rw [crumb_sum,sum_mul, mul_sum, crumb_sum]; rw [←sum_add_distrib]; apply sum_congr rfl; intro i p; rw [←sum_add_distrib]; apply sum_congr rfl; intro j h; unfold f g; rw [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]; simp_rw [crumb_scale]; rw [actualPortLocalMutePair432 i j v u (mem_filter.mp p).2 (mem_filter.mp h).2]; unfold Pastry.mast; ring -- tune
lemma actualPortLocalCrumbPairExp432(v:Tq)(u:v.card=2)(p:Pastry.pane A=0): crumb (exp A).val v=crumb A.val v:=by
 let L:Dough ρ→L[ℝ]ℂ:= LinearMap.toContinuousLinearMap {toFun:=fun i=>crumb i.val v,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
 let V(n:ℕ):=(n.factorial:ℝ)⁻¹ • A^n; change L (exp A)= _; have hp :Summable V:= expSeries_summable' (𝕂:=ℝ) A
 rw [show exp A= _ from (show exp A=∑' i,V i from congrFun (exp_eq_tsum ℝ) A), L.map_tsum hp,tsum_eq_single 1]; swap
 · intro i t; unfold V; rw [map_smul,show L (A^i)=0 from ?_,smul_zero]; obtain _|(_|i):=i
   · rw [pow_zero]; exact Matrix.one_apply_ne' (fun h=>by rw [←h,card_empty] at u; omega) -- tune
   · simp at t
   change crumb (A^(i+1+1)).val v=0; rw [pow_succ,actualPortLocalCrumbPairMul432 _ _ _ u,p,show Pastry.pane _=0 from (by change panHom ρ (A^(i+1))=0; rw [map_pow,show panHom ρ A=0 from p]; exact zero_pow (by omega)),zero_mul,mul_zero,zero_add]
 unfold V; simp only [Nat.factorial_one,Nat.cast_one,inv_one,pow_one,one_smul]; rfl

theorem actualPortLocalCrumbPairFullExp432(X:Dough ρ)(v:Tq)(hv:v.card=2):
    crumb (exp X).val v=Complex.exp (pane X)*crumb X.val v:=by
  let Q:=actualPortPastryResidual432 X
  have hX:X=hollow (pane X)+Q:=by unfold Q actualPortPastryResidual432;abel
  have hq:pane Q=0:=by
    change crumb Q.val ∅=0
    rw [show Q=actualPortPastryResidual432 X from rfl,actualPortPastryResidualCrumb432];simp
  have hn:v≠∅:=fun h=>by rw [h,card_empty] at hv;omega
  nth_rw 1 [hX]
  have hh(z:ℂ):(exp (hollow z:Dough ρ)).val=Complex.exp z • (1:FC ρ):=by
    letI : NormedAlgebra ℚ (Dough ρ):=NormedAlgebra.restrictScalars ℚ ℝ (Dough ρ)
    letI : NormedAlgebra ℚ (FC ρ):=NormedAlgebra.restrictScalars ℚ ℂ (FC ρ)
    change (Subalgebra.val (Dough ρ)) (exp (hollow z))=_
    rw [map_exp (Subalgebra.val (Dough ρ)) (Subalgebra.val (Dough ρ)).toLinearMap.continuous_of_finiteDimensional]
    change exp (z • (1:FC ρ))=_
    let f:ℂ→+*FC ρ:=algebraMap ℂ _
    have he t:f t=t • (1:FC ρ):=Algebra.algebraMap_eq_smul_one _
    have hc:Continuous f:=by
      rw [show (f:ℂ→FC ρ)=fun t=>t • (1:FC ρ) from funext he]
      exact continuous_id.smul continuous_const
    rw [←he,←map_exp f hc,he,Complex.exp_eq_exp_ℂ]
  letI : NormedAlgebra ℚ (Dough ρ):=NormedAlgebra.restrictScalars ℚ ℝ (Dough ρ)
  rw [exp_add]
  change crumb ((exp (hollow (pane X):Dough ρ)).val*(exp Q).val) v=_
  rw [hh,Algebra.smul_mul_assoc,one_mul]
  rw [crumb_scale,actualPortLocalCrumbPairExp432 Q v hv hq,show Q=actualPortPastryResidual432 X from rfl,
    actualPortPastryResidualCrumb432,if_neg hn]
end
end Paper
#print axioms Paper.actualPortLocalCrumbPairMul432
#print axioms Paper.actualPortLocalCrumbPairExp432
#print axioms Paper.actualPortLocalCrumbPairFullExp432
