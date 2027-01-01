import ActualOldReverseRawTaggedPredictor432

/-! Original primary §11.1 short analytic minimizing predictor
on actual protected local hull. Unlike moving raw tagged Q,
use the actual minimizing frames and normalized true means
on their analytic good germ. Total extension below may be
arbitrary outside that germ, but is never differentiated
there and the protected exponent evaluates it only where
original strict support receipts hold. Source only. -/
noncomputable section
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedPathStokes948
  ActualPredictorTrueMean851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

/-- Same full original connector from the genuine minimizing
endpoint frames, no tagged axial fallback in this analytic
short formula. Actual true samples and weights unchanged. -/
def actualOldAnalyticMinConnector432(U:Config n)(e:Link m)(b:TagB):SU2:=
  rawRootedMin432 G U e.1 (G.sampleLeft e b)*
    signedTransport U (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2))*
    (rawRootedMin432 G U (advance e.1 e.2) (G.sampleRight e b))⁻¹

def actualOldAnalyticMinAverage432(U:Config n)(e:Link m):QSpace:=
  actualAvg (actualOldAnalyticMinConnector432 G U e) (rawBondWeight432 G e)

/-- Exact local equality with the original real raw tagged
branch if both actual endpoint sites passed. No global good
site hypothesis or different connector sample. -/
theorem actualOldAnalyticMinConnector_eq432(U:Config n)(a:Site m→TagA)(e:Link m)(b:TagB)
    (hl:rawSiteOK432 G U e.1)(hr:rawSiteOK432 G U (advance e.1 e.2)):
    actualOldAnalyticMinConnector432 G U e b=rawConnector432 G U a e b:=by
  simp [actualOldAnalyticMinConnector432,rawConnector432,rawSelectedFrame432,hl,hr]

theorem actualOldAnalyticMinAverage_eq432(U:Config n)(a:Site m→TagA)(e:Link m)
    (hl:rawSiteOK432 G U e.1)(hr:rawSiteOK432 G U (advance e.1 e.2)):
    actualOldAnalyticMinAverage432 G U e=rawBondAverage432 G U a e:=by
  unfold actualOldAnalyticMinAverage432 rawBondAverage432
  rw [show actualOldAnalyticMinConnector432 G U e=rawConnector432 G U a e from
    funext (fun b=>actualOldAnalyticMinConnector_eq432 G U a e b hl hr)]

/-- Total placeholder value at average zero is irrelevant to
the actual analytic chart; no global measurability claim. Protectors restrict the short
exponent to the true nonzero mean/minimizer analytic domain. -/
def actualOldAnalyticMinQ432(U:Config n)(e:Link m):SU2:=by
  classical
  exact if hn:actualOldAnalyticMinAverage432 G U e≠0 then
    normalizedGroup (actualOldAnalyticMinAverage432 G U e) hn else 1

theorem actualOldAnalyticMinQ_eq432(U:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (hδ:G.δQ≤1)(e:Link m)
    (hl:rawSiteOK432 G U e.1)(hr:rawSiteOK432 G U (advance e.1 e.2))
    (hQ:rawBondOK432 G U a e):
    actualOldAnalyticMinQ432 G U e=rawPredictor432 G U a b hδ e:=by
  have hav:=actualOldAnalyticMinAverage_eq432 G U a e hl hr
  have hn:actualOldAnalyticMinAverage432 G U e≠0:=by
    rw [hav]
    exact rawBondOKNonzero432 G U a e hδ hQ
  simp only [actualOldAnalyticMinQ432,rawPredictor432,rawSelectedBond432,hQ,hn,dif_pos]
  -- normalizedGroup same vector; its proof of nonzero is irrelevant
  rw [hav]

end XuGap.ActualOldReverseRawTaggedPredictor432
