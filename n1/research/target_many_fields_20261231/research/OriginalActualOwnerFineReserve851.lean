import OriginalActualCompleteFineReserve851
import OriginalActualOwnerOmittedSecondary851
import OriginalActualOwnerFailedSelector851

/-! Local actual fine seed/transport reserve on one original H2 owner.
Only actual assigned strong fine rows pay its secondary omission.
The primary H2/H5 geometric closure supplies the support inputs. -/
namespace XuGap.ActualOwnerFineReserve851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualFineSeedReserve851 ActualCompleteFineReserve851
 ActualOwnerFailedSelector851 ActualOwnerOmittedSecondary851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem actualOwnerFineAggregate (A:Finset F) (δ Vcap Cpath Ccount:ℝ)(hcd:0≤X.cd)(hv:0≤Vcap)
    (ht:0<X.t)(hC:0≤Cpath)
    (hsmall:12*Vcap≤Real.sqrt X.cd*δ*X.t)(hlinear:6*Vcap*Real.sqrt X.cd≤X.bf*X.t)
    (hV:∀ p:F,∀ i:Fin 2,∀ a:Fin 3,|pull X.eval (.inl (p,i,a))|≤Vcap)
    (hrow:∀ p:F,∀ a:Fin 3,∑ q:F×Fin 3,|X.ell (p,a) q|≤Cpath)
    (hcol:∀ q:F×Fin 3,∑ p:F×Fin 3,|X.ell p q|≤Cpath)
    (hClosure:∀ p∈D X∩A,∀ a:Fin 3,∀ q:F×Fin 3,
      q.1∉A→X.t<chord (X.fineGroup q.1)→X.ell (p,a) q=0)
    (hcount:X.t^2*((D X∩A).card:ℝ)≤Ccount*X.t*(∑ q∈S X∩A,chord (X.fineGroup q))):
    (∑ p∈A,fineDirectReserve X δ p)-
      3*Vcap*Cpath*(Ccount+1)*(∑ q∈S X∩A,chord (X.fineGroup q))
      ≤∑ p∈A,fineEnergy X.eval p:=by
  classical
  have htot:=ownerTransportAbsTotal (D X∩A) X.fineGroup X.ell A X.t Cpath ht.le hrow hcol hClosure
  change (∑ p∈D X∩A,loss X p)≤3*X.t*Cpath*(D X∩A).card+
      3*Cpath*(∑ q∈S X∩A,chord (X.fineGroup q)) at htot
  have hc':X.t*((D X∩A).card:ℝ)≤Ccount*(∑ q∈S X∩A,chord (X.fineGroup q)):=by
    apply le_of_mul_le_mul_left ?_ ht
    nlinarith only [hcount]
  have hloss:(∑ p∈D X∩A,loss X p)≤
      3*Cpath*(Ccount+1)*(∑ q∈S X∩A,chord (X.fineGroup q)):=by
    have h:=mul_le_mul_of_nonneg_left hc' (mul_nonneg (by norm_num:0≤(3:ℝ)) hC)
    nlinarith only [htot,h]
  have hpoint:(∑ p∈A,(fineDirectReserve X δ p-
      (if X.eval.mask p then 0 else Vcap*loss X p)))≤∑ p∈A,fineEnergy X.eval p:=
    Finset.sum_le_sum (fun p _=>actualFineLower X δ Vcap hcd hv hsmall hlinear hV p)
  rw [Finset.sum_sub_distrib] at hpoint
  have heq:(∑ p∈A,if X.eval.mask p then 0 else Vcap*loss X p)=
      Vcap*(∑ p∈D X∩A,loss X p):=by
    have hs:D X∩A=A.filter (fun p=>X.eval.mask p=false):=by
      ext p
      simp [omittedIff X p,and_comm]
    rw [hs,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    cases X.eval.mask p <;> simp
  rw [heq] at hpoint
  have hfinal := (sub_le_sub_left (mul_le_mul_of_nonneg_left hloss hv) _).trans hpoint
  have he:3*Vcap*Cpath*(Ccount+1)*(∑ q∈S X∩A,chord (X.fineGroup q))=
      Vcap*(3*Cpath*(Ccount+1)*(∑ q∈S X∩A,chord (X.fineGroup q))):=by ring
  rw [he]
  exact hfinal



end
end XuGap.ActualOwnerFineReserve851
#print axioms XuGap.ActualOwnerFineReserve851.actualOwnerFineAggregate
