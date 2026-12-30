import OriginalActualOwnerFineAbsorption851
import OriginalActualNativeH2OwnerJoin851

/-! True local strong witness count: actual stored oriented face, native
signed distance, logarithmic selector radius, original joined H2 owner.
No independent count bound or a global strong sum for each owner. -/
namespace XuGap.ActualNativeOwnerFineCount851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualCompleteFineReserve851 ActualOwnerFailedSelector851
 ActualFailedSelectorWitnessPrice851 ActualStoredFaceSelectorPrice851
 ActualNativeFaceSelectorBall851 ActualNativeH2OwnerJoin851
 ActualOwnerFineReserve851 ActualOwnerFineAbsorption851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def fineAnchor (p:F):Site n:=anchor (X.fx p)

theorem nativeSupSymm (x y:Site n):nativeSupDist x y=nativeSupDist y x:=by
  classical
  have h(a b:Site n):nativeSupDist a b≤nativeSupDist b a:=by
    obtain ⟨r,hr,hR⟩:=nativeSupSpec b a
    have he:torusShift a (fun i=> -r i)=b:=by
      funext i
      have hx:=congrFun hr i
      simp only [torusShift] at hx ⊢
      rw [Int.cast_neg,←hx,add_neg_cancel_right]
    exact Nat.find_min' (existsRadius a b) ⟨fun i=> -r i,he,fun i=>by simpa only [abs_neg] using hR i⟩
  exact le_antisymm (h x y) (h y x)

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero m] in
/-- In the actual seed roster, the strong failed selector witness is
within the same joined owner. Its logarithmic radius is already bounded
by the original r/50 path cut on this genuine stage. -/
theorem actualWitnessAssigned (A:Finset F)(R c:ℝ)(ht:0<X.t)(hs:0<X.rsel)
    (hR:0<R)(hc:0≤c)(hcR:2*c≤R)
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hlog:∀ q∈S X,X.rsel*Real.log (chord (X.fineGroup q)/X.t)≤R/50+c)
    (hSeed:∀ p∈D X∩A,∃ s∈A,(nativeSupDist (fineAnchor X s) (fineAnchor X p):ℝ)≤2*R+c)
    (hJoin:∀ s∈A,∀ q∈S X,(nativeSupDist (fineAnchor X s) (fineAnchor X q):ℝ)≤20*R → q∈A)
    (p:F)(hp:p∈D X)(hpA:p∈A):
    ∃ q∈S X,q∈A ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t)):=by
  have hdpos:∀ p q:F,0≤X.df p q:=by
    intro p q; rw [hd]; exact Nat.cast_nonneg _
  obtain ⟨q,hq,hb⟩:=failed_has_strong_witness X.t X.rsel ht hs X.df hdpos
    (fun p=>chord (X.fineGroup p)) p hp
  obtain ⟨s,hsA,hsp⟩:=hSeed p (Finset.mem_inter.mpr ⟨hp,hpA⟩)
  have hdist:X.df p q≤X.rsel*Real.log (chord (X.fineGroup q)/X.t):=(Finset.mem_filter.mp hb).2
  rw [hd] at hdist
  have hpq:(nativeSupDist (fineAnchor X p) (fineAnchor X q):ℝ)≤R/50+c:=by
    rw [nativeSupSymm (fineAnchor X p) (fineAnchor X q)]
    exact hdist.trans (hlog q hq)
  have hj:=actualNearOwnerJoin (fineAnchor X s) (fineAnchor X p) (fineAnchor X q) R c hR hc hsp hpq hcR
  exact ⟨q,hq,hJoin s hsA q hq hj,hb⟩

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero m] in
/-- Replace local hcount by physical native face cardinality. -/
theorem actualOwnerNativeCount (A:Finset F)(ht:0<X.t)(hs:0<X.rsel)
    (hface:Function.Injective (fun p:F=>(X.fx p,X.fμ p,X.fν p)))
    (hd:∀ p q:F,X.df p q=faceDist (fineAnchor X) p q)
    (hOwner:∀ p∈D X,p∈A→∃ q∈S X,q∈A ∧ p∈ball X.df q (X.rsel*Real.log (chord (X.fineGroup q)/X.t))):
    X.t^2*((D X∩A).card:ℝ)≤256*256*(max 1 X.rsel)^4*X.t*(∑ q∈S X∩A,chord (X.fineGroup q)):=by
  let orient:F→Fin 4×Fin 4:=fun p=>(X.fμ p,X.fν p)
  have hinj:Function.Injective (fun p:F=>(fineAnchor X p,orient p)):=by
    intro p q hh
    apply hface
    exact faceInjective hh
  have hd':X.df=faceDist (fineAnchor X):=funext (fun p=>funext (hd p))
  have hBall:∀ z R,0≤R→((ball X.df z R).card:ℝ)≤256*(1+R)^4:=by
    rw [hd']; exact faceBallCard (fineAnchor X) orient hinj
  have hh:=ownerFailedCountWeighted A X.t X.rsel 256 ht hs (by norm_num) X.df
    (fun p=>chord (X.fineGroup p)) hOwner hBall
  have hh':=mul_le_mul_of_nonneg_left hh (sq_nonneg X.t)
  calc
    _ ≤ X.t^2*(256*256*(max 1 X.rsel)^4*(∑ q∈S X∩A,chord (X.fineGroup q)/X.t)):=hh'
    _ = _:=by rw [←Finset.sum_div]; field_simp [ht.ne']

end
end XuGap.ActualNativeOwnerFineCount851
#print axioms XuGap.ActualNativeOwnerFineCount851.nativeSupSymm
#print axioms XuGap.ActualNativeOwnerFineCount851.actualWitnessAssigned
#print axioms XuGap.ActualNativeOwnerFineCount851.actualOwnerNativeCount
