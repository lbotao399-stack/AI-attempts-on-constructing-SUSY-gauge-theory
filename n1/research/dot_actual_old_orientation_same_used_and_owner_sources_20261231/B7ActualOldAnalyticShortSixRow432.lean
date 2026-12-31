import OriginalActualEnergyOccurrence851
import OriginalActualPhysicalRowsBuild851
import Mathlib.Tactic

/-! Original primary §11.1 pp142–143 analytic short energy row
on intact ACTUAL regular hull outside H200. Replace ONLY the
stated clipped direct base by cd*r²/2, kept masks by one,
and output carry by full unclipped e'_q. Other numerical
vectors/matrices are the actual same compact group physical
rows (including true Q minimizing germ). No global good field
or differentiation of Borel selectors. Proof source only. -/
noncomputable section
namespace XuGap.ActualEnergyOccurrence851
open ActualSixPhysicalRows851 Matrix
open scoped Matrix BigOperators
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
variable (D:Rows F B C K)

def actualOldAnalyticFineBase432(p:F):ℝ:=
  D.cd*(D.r p)^2/2+(∑c:Fin 3,(D.fine (p,1,c))^2)/2

def actualOldAnalyticCoarseBase432(q:C):ℝ:=
  D.cdc*(D.rc q)^2/2+(∑c:Fin 3,(D.coarse (q,1,c))^2)/2

def actualOldAnalyticPull432:InputRow F B→ℝ:=D.M *ᵥ D.coarse
def actualOldAnalyticCompl432:K→ℝ:=D.N *ᵥ D.coarse

def actualOldAnalyticRawValue432:RawRow F B C K→ℝ
  | .inl p=>actualOldAnalyticFineBase432 D p-
      (∑i:Fin 2,∑c:Fin 3,actualOldAnalyticPull432 D (.inl (p,i,c))*D.fine (p,i,c))+
      (∑i:Fin 2,∑c:Fin 3,(actualOldAnalyticPull432 D (.inl (p,i,c)))^2)/2
  | .inr (.inl b)=>noiseBase D b-
      (∑c:Fin 3,actualOldAnalyticPull432 D (.inr (b,c))*D.noise (b,c))+
      (∑c:Fin 3,(actualOldAnalyticPull432 D (.inr (b,c)))^2)/2
  | .inr (.inr (.inl q))=>
      (∑i:Fin 2,∑c:Fin 3,D.coarse (q,i,c)*D.coarse (q,i,c))-
      (∑i:Fin 2,∑c:Fin 3,(D.coarse (q,i,c))^2)/2-actualOldAnalyticCoarseBase432 D q
  | .inr (.inr (.inr (.inl q)))=>
      ∑i:Fin 2,∑c:Fin 3,D.coarse (q,i,c)*((D.Mᵀ *ᵥ eAll D) (q,i,c)-D.coarse (q,i,c))
  | .inr (.inr (.inr (.inr (.inl k))))=>(actualOldAnalyticCompl432 D k)^2/2
  | .inr (.inr (.inr (.inr (.inr q))))=>
      (∑i:Fin 2,∑c:Fin 3,D.coarse (q,i,c)*((defectMatrix D *ᵥ D.coarse) (q,i,c)))/2

/-- The literal original coarse carry equal to full row requires
only the actual own relevant coarse column. Both original
selector and actual unclipped threshold explicit. -/
theorem actualOldAnalyticCarryAt432(q:CC C)
    (ht:0≤D.rc q.1)(h: D.rc q.1≤D.tc)(hm:D.maskc q.1=true):
    carry D q=D.coarse q:=by
  unfold carry coarseCarry
  split
  · have hc:clamp D.tc (D.rc q.1)=1:=by
      by_cases hz:D.rc q.1=0
      · simp [clamp,hz]
      · have hh:0<D.rc q.1:=lt_of_le_of_ne ht (Ne.symm hz)
        simp [clamp,hz,min_eq_left ((le_div_iff₀ hh).mpr (by simpa using h))]
    simp [hc]
  · simp [hm]

/-- Local support equality of a full finite matrix-row
contraction. Actual complete possible supports are registered
before use; this pointwise identity is valid even when other
rows at distant flags have clipped selectors. -/
theorem actualOldAnalyticMulVecAt432 {I:Type}[Fintype I]
    (A:Matrix I (CC C) ℝ)(i:I)
    (h:∀j,A i j≠0→carry D j=D.coarse j):
    (A *ᵥ carry D) i=(A *ᵥ D.coarse) i:=by
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz:A i j=0
  · simp [hz]
  · rw [h j hz]

theorem actualOldAnalyticFineExact432(p:F)
    (hr:D.r p≤D.t)(hm:D.mask p=true)
    (hp:∀i:Fin 2,∀c:Fin 3,∀j,
      D.M (.inl (p,i,c)) j≠0→carry D j=D.coarse j):
    rawValue D (.inl p)=actualOldAnalyticRawValue432 D (.inl p):=by
  have hp':∀i:Fin 2,∀c:Fin 3,pull D (.inl (p,i,c))=actualOldAnalyticPull432 D (.inl (p,i,c)):=
    fun i c=>actualOldAnalyticMulVecAt432 D D.M _ (hp i c)
  simp [rawValue,actualOldAnalyticRawValue432,fineEnergy,fineBase,
    actualOldAnalyticFineBase432,clipped,hr,hm,hp']

theorem actualOldAnalyticNoiseExact432(b:B)
    (hp:∀c:Fin 3,∀j,D.M (.inr (b,c)) j≠0→carry D j=D.coarse j):
    rawValue D (.inr (.inl b))=actualOldAnalyticRawValue432 D (.inr (.inl b)):=by
  have hp':∀c:Fin 3,pull D (.inr (b,c))=actualOldAnalyticPull432 D (.inr (b,c)):=
    fun c=>actualOldAnalyticMulVecAt432 D D.M _ (hp c)
  simp [rawValue,actualOldAnalyticRawValue432,noiseEnergy,hp']

theorem actualOldAnalyticCoarseExact432(q:C)
    (hr:D.rc q≤D.tc)(hm:D.maskc q=true)
    (hc:∀i:Fin 2,∀c:Fin 3,carry D (q,i,c)=D.coarse (q,i,c)):
    rawValue D (.inr (.inr (.inl q)))=actualOldAnalyticRawValue432 D (.inr (.inr (.inl q))):=by
  simp [rawValue,actualOldAnalyticRawValue432,coarseEnergy,coarseBase,
    actualOldAnalyticCoarseBase432,clipped,hr,hm,hc]

theorem actualOldAnalyticMismatchExact432(q:C)
    (hc:∀i:Fin 2,∀c:Fin 3,carry D (q,i,c)=D.coarse (q,i,c)):
    rawValue D (.inr (.inr (.inr (.inl q))))=
    actualOldAnalyticRawValue432 D (.inr (.inr (.inr (.inl q)))):=by
  simp [rawValue,actualOldAnalyticRawValue432,mismatchEnergy,hc]

theorem actualOldAnalyticComplExact432(k:K)
    (hc:∀j,D.N k j≠0→carry D j=D.coarse j):
    rawValue D (.inr (.inr (.inr (.inr (.inl k)))))=
    actualOldAnalyticRawValue432 D (.inr (.inr (.inr (.inr (.inl k))))):=by
  simp [rawValue,actualOldAnalyticRawValue432,complementEnergy,compl,actualOldAnalyticCompl432,
    actualOldAnalyticMulVecAt432 D D.N k hc]

theorem actualOldAnalyticDefectExact432(q:C)
    (hc:∀i:Fin 2,∀c:Fin 3,carry D (q,i,c)=D.coarse (q,i,c))
    (hd:∀i:Fin 2,∀c:Fin 3,∀j,defectMatrix D (q,i,c) j≠0→carry D j=D.coarse j):
    rawValue D (.inr (.inr (.inr (.inr (.inr q)))))=
    actualOldAnalyticRawValue432 D (.inr (.inr (.inr (.inr (.inr q))))):=by
  have hd':∀i:Fin 2,∀c:Fin 3,
      (defectMatrix D *ᵥ carry D) (q,i,c)=(defectMatrix D *ᵥ D.coarse) (q,i,c):=
    fun i c=>actualOldAnalyticMulVecAt432 D (defectMatrix D) _ (hd i c)
  simp [rawValue,actualOldAnalyticRawValue432,defectEnergy,hc,hd']

end XuGap.ActualEnergyOccurrence851
