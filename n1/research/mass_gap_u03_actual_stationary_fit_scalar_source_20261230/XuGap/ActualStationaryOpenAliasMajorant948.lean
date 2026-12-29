import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! Original open rectangular end bound Eq(3), including fine
difference factor. The global 4D alias majorant is summable
uniformly in odd box width, without a growing number of alias
labels or arbitrary fitted column. -/
noncomputable section
namespace XuGap.ActualStationaryOpenAliasMajorant948
set_option maxHeartbeats 700000
open scoped BigOperators

def decay (r:ℤ):ℝ:=1/(1+|(r:ℝ)|)^2

theorem decay_nonneg (r:ℤ):0≤decay r:=by unfold decay;positivity

theorem decay_summable : Summable decay := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h:Summable (fun n:ℕ=>1/(1+(n:ℝ))^2):=by
    have hh:= (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    simpa [abs_of_nonneg (by positivity:0≤(↑(_ :ℕ):ℝ)+1),Real.rpow_natCast,mul_comm,add_comm] using hh
  constructor <;> simpa [decay] using h

def coordEquiv (d:ℕ):(Fin (d+1)→ℤ)≃ℤ×(Fin d→ℤ) where
  toFun f:=(f 0,fun i=>f i.succ)
  invFun p:=Fin.cons p.1 p.2
  left_inv f:=by funext i; exact Fin.cases rfl (fun _=>rfl) i
  right_inv p:=by cases p;simp

theorem product_decay_summable (d:ℕ):Summable (fun r:Fin d→ℤ=>∏ i,decay (r i)):=by
  induction d with
  | zero=>
    letI:Fintype (Fin 0→ℤ):=Fintype.ofSubsingleton (fun i=>Fin.elim0 i)
    exact (hasSum_fintype _).summable
  | succ d ih=>
    have h:=decay_summable.mul_of_nonneg ih decay_nonneg (fun _=>Finset.prod_nonneg (fun _ _=>decay_nonneg _))
    have h2:Summable ((fun p:ℤ×(Fin d→ℤ)=>decay p.1*(∏ i:Fin d,decay (p.2 i))) ∘ coordEquiv d):=((coordEquiv d).summable_iff).mpr h
    refine h2.congr ?_
    intro r
    change decay (r 0)*(∏ i:Fin d,decay (r i.succ))=∏ i:Fin (d+1),decay (r i)
    rw [Fin.prod_univ_succ]

theorem one_add_sum_le_prod {ι:Type*} (s:Finset ι) (x:ι→ℝ) (h:∀ i∈s,0≤x i):
    1+∑ i∈s,x i≤∏ i∈s,(1+x i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hx:=h i (by simp)
    have hs:0≤∑ j∈s,x j:=Finset.sum_nonneg (fun j hj=>h j (by simp [hj]))
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (fun j hj=>h j (by simp [hj]))) (by linarith))
    nlinarith [mul_nonneg hx hs]

def aliasDist (r:Fin 4→ℤ):ℝ:=∑ i,|(r i:ℝ)|
def aliasProd (r:Fin 4→ℤ):ℝ:=∏ i,(1+|(r i:ℝ)|)

theorem aliasProd_ge (r:Fin 4→ℤ):1+aliasDist r≤aliasProd r:=
  one_add_sum_le_prod _ _ (fun _ _=>abs_nonneg _)

theorem alias_majorant (r:Fin 4→ℤ) (j m:ℕ) (hj:1≤j) (hm:j+1≤m):
    (1+aliasDist r)^(j-1)/(aliasProd r)^m≤∏ i,decay (r i):=by
  have hd:0≤aliasDist r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hP:1≤aliasProd r:=by linarith [aliasProd_ge r]
  have hP0:0<aliasProd r:=by linarith
  have h1: (1+aliasDist r)^(j-1)≤(aliasProd r)^(j-1):=
    pow_le_pow_left₀ (by linarith) (aliasProd_ge r) _
  have h2:(aliasProd r)^(j+1)≤(aliasProd r)^m:=pow_le_pow_right₀ hP hm
  calc
    _≤(aliasProd r)^(j-1)/(aliasProd r)^(j+1):=
      div_le_div_of_nonneg_left (pow_nonneg hP0.le _) (pow_pos hP0 _) h2 |>.trans' (div_le_div_of_nonneg_right h1 (by positivity))
    _=1/(aliasProd r)^2:=by
      have he:j+1=j-1+2:=by omega
      rw [he,pow_add]
      field_simp
    _=∏ i,decay (r i):=by
      unfold aliasProd decay
      rw [←Finset.prod_pow]
      calc
        _=(∏ _i:Fin 4,(1:ℝ))/(∏ i:Fin 4,(1+|(r i:ℝ)|)^2):=by simp
        _=_:=(Finset.prod_div_distrib).symm

end XuGap.ActualStationaryOpenAliasMajorant948
end
#print axioms XuGap.ActualStationaryOpenAliasMajorant948.decay_summable
#print axioms XuGap.ActualStationaryOpenAliasMajorant948.product_decay_summable
#print axioms XuGap.ActualStationaryOpenAliasMajorant948.alias_majorant
