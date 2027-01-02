import ActualSameTagGlobalPull
import YM.CF.Haro.Chord
/-! Actual projected same-charge kernel. No invocation of mixed NullW.
Native source candidate; not yet compiled. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace YM.CF.Tap.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker
open YM.CF.Tap
attribute [local instance] opCStarAlgebra
variable {ι:Type*}[Fintype ι][DecidableEq ι]{A:Cover→ℂ}{a m}{H:ι→ℝ}
private lemma spread (p:Cp m A a)(q:1≤m)(h:∀ i:Axis,(∑' x:Cover,(x i:ℂ)*A x)=0)(k:(∑' x,A x)=0)(F:List Axis→Cover→ι→ℂ)(i:ι):
 Summable (fun x:Cover=> A x*(F [] 0 i+trix F x i)) ∧ (∑' x:Cover,A x*(F [] 0 i+trix F x i))=0:=by
 let V(j:Axis)(x:Cover):= ((x j:ℂ)*A x)*F [j] 0 i
 have he(j): Summable (V j):=((moments p q j).1).mul_right _
 have hp:Summable fun x=>∑ j,V j x:= summable_sum (fun i _=> he i)
 have ht(x): A x*(F [] 0 i+trix F x i)= A x*F [] 0 i+ ∑ j,V j x:=by simp only [mul_add,trix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _; unfold V; ring
 simp_rw [ht]; have hl:= (p.falls.2.1.of_norm).mul_right (F [] 0 i); refine ⟨hl.add hp,?_⟩; rw [hl.tsum_add hp,tsum_mul_right,k,Summable.tsum_finsetSum (fun j _=>he j)]; simp_rw [V,tsum_mul_right,h,zero_mul, sum_const_zero,add_zero] -- tune
lemma charged_stage_p {F:List Axis→Cover→ι→ℂ}(p:Cp m A a)(q:1≤m)(h:∀ i:Axis,(∑' x:Cover,(x i:ℂ)* A x)=0)(k:(∑' x,A x)=0)(u:∀ i, 1≤ H i){B:ℝ}(v:∀ x, paidX H (thorn F x) ≤B*tweight m x)(z:0≤ B): paidX H (fun i=>∑' x,A x*F [] x i) ≤ B*a:=by
 let P(x:Cover):=‖A x‖*(B*tweight m x); have he(x): P x=B*(tweight m x*‖A x‖):=by unfold P; ring
 have hp: Summable P:=funext he ▸ p.2.1.mul_left B
 let G(x:Cover)(i:ι):=A x* thorn F x i
 have hT(x): paidX H (G x) ≤ P x :=by
    change paidX H (A x • thorn F x)≤ _; rw [p_smul]; exact mul_le_mul_of_nonneg_left (v x) (norm_nonneg _)
 let Q(x:Cover)(i:ι):= H i *‖G x i‖; have hu(x i):0≤Q x i:=mul_nonneg (zero_le_one.trans (u _)) (norm_nonneg _)
 have hh x i : Q x i ≤ P x := le_trans (Finset.single_le_sum (fun i _=>hu x i) (mem_univ _)) (hT x)
 have hd(x i): ‖G x i‖≤ Q x i:=le_mul_of_one_le_left (norm_nonneg _) (u i)
 have hv (i): Summable (fun x=> ‖G x i‖):= hp.of_nonneg_of_le (fun x=>norm_nonneg _) (fun x=>(hd x i).trans (hh x i))
 unfold paidX; calc
   _ ≤ ∑ i,∑' x,Q x i:=by
      apply sum_le_sum; intro i _; obtain ⟨hj,hk⟩:=spread p q h k F i
      have hz(x): A x* F [] x i= G x i + A x* (F [] 0 i + trix F x i):=by unfold G thorn; rw [Pi.sub_apply,Pi.add_apply,mul_sub,sub_add_cancel]
      simp_rw [hz]; rw [(hv i).of_norm.tsum_add hj,hk,add_zero]; unfold Q; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hv i)) (zero_le_one.trans (u i))
   _ ≤ ∑' x,P x:=by
     have hp'(i):Summable fun x=>Q x i:= (hv i).mul_left _
     rw [← Summable.tsum_finsetSum (fun i _=>hp' i)]; exact (summable_sum (fun i _=>hp' i)).tsum_le_tsum hT hp
   _ ≤ _:=by simp_rw [funext he,tsum_mul_left]; exact mul_le_mul_of_nonneg_left p.2.2 z

/-- The actual postprojection moments, on the same-type kernel, not mixed potion. -/
structure ChargedMoments (m:ℕ)(A:Cover→Pal)(k:ℝ):Prop where
 rail : RailP m A k
 zero : ∀ i j, (∑' x:Cover,A x i j)=0
 first : ∀ i j (d:Axis),(∑' x:Cover,(x d:ℂ)*A x i j)=0
/-- Conjugation of an individual native wing preserves its exact Taylor remainder.
Only the wing is conjugated, not the input charged kernel. -/
lemma thorn_conj (F:List Axis→Cover→ι→ℂ)(x:Cover):
    thorn (fun D z i=>star (F D z i)) x=
      fun i=>star (thorn F x i):=by
  ext i
  simp [thorn,trix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,star_sum]
lemma charged_stage_conj {F:List Axis→Cover→ι→ℂ}(p:Cp m A a)(q:1≤m)
    (h:∀ d:Axis,(∑' x:Cover,(x d:ℂ)*A x)=0)(k:(∑' x,A x)=0)
    (u:∀ i,1≤ H i){B:ℝ}(v:∀ x,paidX H (thorn F x)≤B*tweight m x)(z:0≤ B):
    paidX H (fun i=>∑' x,A x*star (F [] x i))≤ B*a:=by
  apply charged_stage_p p q h k u _ z
  intro x
  rw [thorn_conj]
  simpa [paidX,norm_star] using v x

/-- An actual signed-periodized wing at the same tag. Only the wing is
conjugated when b=true; AP wind is real and is unchanged. -/
def cwing {f c:Side}(b:Bool)(V:Matrix (Single f) (Single c) ℂ):
    Matrix (Single f) (Single c) ℂ:=if b then V.map star else V

lemma charged_giant (j m:ℕ)(h:Even j)(v:4≤j)(p:2≤m)(u b:Bool):
    ∃ B:ℝ,0<B∧∀ {c f:Side}(G:Ratio c f)(w:Odd G.count.val)(T:Script Male),
    Use j G.count @T → ∀ (M:Male)(I:Cover→Pal)(k:ℝ),
    ChargedMoments m I k → ∀ x:Single f,
    let K:=love f (Rush.cart f I)*cwing b (fan G w T j u M [])
    paidX (streak G m x) (fun y:Single c=>K x y)≤ B*k*lace 2 G.count:=by
  obtain ⟨D,d,Y⟩:=resto j m h v p u
  let l:=Fintype.card (coneA SU.Slot)
  refine ⟨D*l,by positivity,fun {c f} G w T s M I k Q x=>?_⟩
  obtain ⟨⟨x,a⟩,i⟩:=x
  intro K
  let z:Single f:=((x,a),i)
  let F:=fan G w T j u M []
  let V(b':coneA SU.Slot):Single f:=((x,b'.1),b'.2)
  let X(b':coneA SU.Slot)(y:Single c):=∑' q:Cover,I q (a,i) b'*
      (if b then star (pax G w T j u M (V b') [] q y)
       else pax G w T j u M (V b') [] q y)
  have hp(b'):paidX (streak G m z) (X b')≤ D*lace 2 G.count*k:=by
    cases b
    · apply charged_stage_p (Q.rail (a,i) b') (by omega)
        (Q.first _ _) (Q.zero _ _) (fun y=>by unfold streak gum;exact one_le_pow₀ (by simp))
        (Y G w T s M (V b')) (by unfold lace;positivity)
    · apply charged_stage_conj (Q.rail (a,i) b') (by omega)
        (Q.first _ _) (Q.zero _ _) (fun y=>by unfold streak gum;exact one_le_pow₀ (by simp))
        (Y G w T s M (V b')) (by unfold lace;positivity)
  have hm:(fun y:Single c=>K z y)=∑ b',X b':=by
    ext y
    simp only [Finset.sum_apply,X]
    change (love f (Rush.cart f I)*cwing b F) z y=_
    rw [mornY (cwing b F) I x (a,i) y k m Q.rail]
    apply sum_congr rfl
    intro b' _
    apply tsum_congr
    intro q
    cases b <;> simp [pax,cwing,F,V,plot,star_mul,Rush.wind,Rush.fee_real]
  change paidX _ (fun y=> K z y)≤_
  rw [hm]
  have hR:∀ y,0≤ streak G m z y:=fun _=>streak_pos ..
  refine (show paidX (streak G m z) (∑ b',X b')≤∑ b',paidX (streak G m z) (X b') from ?_).trans
    ((sum_le_sum (fun b' _=>hp b')).trans_eq ?_)
  · unfold paidX
    rw [sum_comm]
    simp_rw [Finset.sum_apply]
    apply sum_le_sum
    intro y _
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (hR y)
  · simp [l]
    ring
end YM.CF.Tap.Charged
