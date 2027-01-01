import OriginalActualNativeReserveFromCarry851
import OriginalActualStoredFaceSelectorPrice851

/-! Literal native fine-row reserve, paying the actual omitted secondary
rows from true strong curvature rows. The support roster is the complete
actual typed finite fine face list, not separately duplicated witnesses.
Local owner restriction and crossing support must be supplied separately. -/
namespace XuGap.ActualCompleteFineReserve851
open ActualPhysicalRowPriceBinding851 ActualPhysicalRowsBuild851
 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
 ActualOmittedSecondaryTransportPrice851 ActualFineSeedReserve851
 ActualStoredFaceSelectorPrice851 ActualNativeReserveFromCarry851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def D : Finset F:=ActualFailedSelectorWitnessPrice851.failed X.t X.rsel X.df
  (fun p=>chord (X.fineGroup p))

def S : Finset F:=ActualFailedSelectorWitnessPrice851.strong X.t
  (fun p=>chord (X.fineGroup p))

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem omittedIff (p:F):p∈D X ↔ X.eval.mask p=false:=by
  classical
  unfold D ActualFailedSelectorWitnessPrice851.failed
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  have h: X.eval.mask p=true ↔ ∀ q:F,
      chord (X.fineGroup q)≤X.t*Real.exp (X.df p q/X.rsel):=by
    exact retained_iff X.t X.rsel X.df (fun p=>chord (X.fineGroup p)) p
  cases hm:X.eval.mask p <;> simp_all

def loss (p:F):ℝ:=∑ a:Fin 3,|e X.fineGroup X.ell p a|

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem sumOmitted :
    (∑ p:F,if X.eval.mask p then 0 else loss X p)=∑ p∈D X,loss X p:=by
  classical
  unfold D
  rw [ActualFailedSelectorWitnessPrice851.failed,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  have h:=omittedIff X p
  unfold D ActualFailedSelectorWitnessPrice851.failed at h
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h
  cases hm:X.eval.mask p <;> simp_all

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] in
/-- Full fine-list aggregate with a genuine native selector witness price.
The positive strong linear reserve after the secondary payment is explicit. -/
theorem actualFineAggregate (δ Vcap Cpath Ccount:ℝ)(hcd:0≤X.cd)(hv:0≤Vcap)
    (ht:0<X.t)(hC:0≤Cpath)
    (hsmall:12*Vcap≤Real.sqrt X.cd*δ*X.t)(hlinear:6*Vcap*Real.sqrt X.cd≤X.bf*X.t)
    (hV:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,|pull X.eval (.inl (p,i,a))|≤Vcap)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hcount:X.t^2*((D X).card:ℝ)≤Ccount*X.t*(∑ q∈S X,chord (X.fineGroup q))):
    (∑ p:F,fineDirectReserve X δ p)-
      3*Vcap*Cpath*(Ccount+1)*(∑ q∈S X,chord (X.fineGroup q))
      ≤∑ p:F,fineEnergy X.eval p:=by
  classical
  have htot:=transportAbsTotal (D X) X.fineGroup X.ell X.t Cpath ht.le hrow hcol
  change (∑ p∈D X,loss X p)≤3*X.t*Cpath*(D X).card+
      3*Cpath*(∑ q∈S X,chord (X.fineGroup q)) at htot
  have hc':X.t*((D X).card:ℝ)≤Ccount*(∑ q∈S X,chord (X.fineGroup q)):=by
    apply le_of_mul_le_mul_left ?_ ht
    nlinarith only [hcount]
  have hloss:(∑ p∈D X,loss X p)≤
      3*Cpath*(Ccount+1)*(∑ q∈S X,chord (X.fineGroup q)):=by
    have h:=mul_le_mul_of_nonneg_left hc' (mul_nonneg (by norm_num:0≤(3:ℝ)) hC)
    nlinarith only [htot,h]
  have hpoint:(∑ p:F,(fineDirectReserve X δ p-
      (if X.eval.mask p then 0 else Vcap*loss X p)))≤∑ p:F,fineEnergy X.eval p:=
    Finset.sum_le_sum (fun p _=>actualFineLower X δ Vcap hcd hv hsmall hlinear hV p)
  rw [Finset.sum_sub_distrib] at hpoint
  have heq:(∑ p:F,if X.eval.mask p then 0 else Vcap*loss X p)=
      Vcap*(∑ p∈D X,loss X p):=by
    rw [←sumOmitted X,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    cases X.eval.mask p <;> simp
  rw [heq] at hpoint
  have hfinal := (sub_le_sub_left (mul_le_mul_of_nonneg_left hloss hv) _).trans hpoint
  have he:3*Vcap*Cpath*(Ccount+1)*(∑ q∈S X,chord (X.fineGroup q))=
      Vcap*(3*Cpath*(Ccount+1)*(∑ q∈S X,chord (X.fineGroup q))):=by ring
  rw [he]
  exact hfinal


omit [Fintype B] [Fintype K] [DecidableEq C] in
/-- Replace the count hypothesis by the exact actual stored face roster
and its physical anchor metric. No independent count price. -/
theorem actualNativeFineAggregate (δ Vcap Cpath:ℝ)(hcd:0≤X.cd)(hv:0≤Vcap)
    (ht:0<X.t)(hs:0<X.rsel)(hC:0≤Cpath)
    (hsmall:12*Vcap≤Real.sqrt X.cd*δ*X.t)(hlinear:6*Vcap*Real.sqrt X.cd≤X.bf*X.t)
    (hV:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,|pull X.eval (.inl (p,i,a))|≤Vcap)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hface:Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p)))
    (hd:∀ p q:F,X.df p q=actualD (X.fx p,X.fμ p,X.fν p)
      (X.fx q,X.fμ q,X.fν q)):
    (∑ p:F,fineDirectReserve X δ p)-
      3*Vcap*Cpath*(256*256*(max 1 X.rsel)^4+1)*
      (∑ q∈S X,chord (X.fineGroup q))≤∑ p:F,fineEnergy X.eval p:=by
  let face:F↪StoredFace (n:=n):=⟨fun p=>(X.fx p,X.fμ p,X.fν p),hface⟩
  apply actualFineAggregate X δ Vcap Cpath (256*256*(max 1 X.rsel)^4)
    hcd hv ht hC hsmall hlinear hV hrow hcol
  have h:=restrictedFaceFailedPrice X.U face X.t X.rsel ht hs
  have hdist:X.df=(fun p q=>actualD (face p) (face q)):=by
    funext p q
    exact hd p q
  unfold D S
  rw [hdist]
  exact h

end
end XuGap.ActualCompleteFineReserve851
#print axioms XuGap.ActualCompleteFineReserve851.omittedIff
#print axioms XuGap.ActualCompleteFineReserve851.sumOmitted
#print axioms XuGap.ActualCompleteFineReserve851.actualFineAggregate

#print axioms XuGap.ActualCompleteFineReserve851.actualNativeFineAggregate
