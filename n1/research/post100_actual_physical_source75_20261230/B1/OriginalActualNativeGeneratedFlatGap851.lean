import OriginalActualNativeAxialWitnessGenerator851

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.ActualNativeGeneratedFlatGap851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851 ActualNativeSignedRootedPredictor851
  ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851 ActualNativeAxialWitnessGenerator851
open scoped BigOperators
open Finset
variable {n : ℕ} [NeZero n]

/-- Full physical native read set of all genuine pair/order paths
in one original frame patch, before evaluating any coefficient. -/
def allPairReads {S J : Type} [Fintype S] [Fintype J]
    (site : S→Site n) (path : S→S→J→List Step) : Finset (Link n) := by
  classical
  exact univ.biUnion fun x=>univ.biUnion fun y=>univ.biUnion fun j=>
    (pathReads (site x) (path x y j)).toFinset

theorem pairRead_mem {S J : Type} [Fintype S] [Fintype J]
    (site : S→Site n) (path : S→S→J→List Step) (x y:S) (j:J)
    (f:Link n) (hf:f∈pathReads (site x) (path x y j)) :
    f∈allPairReads site path := by
  classical
  unfold allPairReads
  exact mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr
    ⟨y,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,by simpa using hf⟩⟩⟩

/-- Full literal physical read set for the actual crossing Poincare row:
the two true frame patches, all connector samples and the exact tree path. -/
def crossingReads {S T J K I : Type} [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    (site : S→Site n) (site' : T→Site n)
    (path : S→S→J→List Step) (path' : T→T→K→List Step)
    (root:S) (left:I→S) (conn:I→List Step) (treePath:List Step) : Finset (Link n) := by
  classical
  exact allPairReads site path ∪ allPairReads site' path' ∪
    (univ.biUnion fun i=>(pathReads (site (left i)) (conn i)).toFinset) ∪
      (pathReads (site root) treePath).toFinset

/-- Fully generated actual flat crossing patch inequality. Pair paths,
connector paths and tree words are physical inputs, with their true
endpoints, normalized original weights and actual fixed linear length
bounds. The actual local read set, axial curl set and all AxialWitness
rows are generated from them rather than supplied separately. -/
theorem generatedCrossingGap {S T J K I : Type}
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    [Fintype J] [Fintype K] [Fintype I]
    (site : S→Site n) (site' : T→Site n)
    (path : S→S→J→List Step) (path' : T→T→K→List Step)
    (w : J→ℝ) (w' : K→ℝ) (hw0:∀ j,0≤w j) (hw'0:∀ j,0≤w' j)
    (hw : ∑ j,w j=1) (hw' : ∑ j,w' j=1)
    (he : ∀ x y j,endSigned (site x) (path x y j)=site y)
    (he' : ∀ x y j,endSigned (site' x) (path' x y j)=site' y)
    (root : S) (root' : T) (left : I→S) (right : I→T)
    (conn : I→List Step) (weight : I→ℝ) (hweight0:∀ i,0≤weight i)
    (hweight : ∑ i,weight i=1)
    (hc : ∀ i,endSigned (site (left i)) (conn i)=site' (right i))
    (a : Cochain n) (base : Site n) (e : Link n) (p q : List Step)
    (hp : endSigned (site root) p=e.1)
    (hq : endSigned (advance e.1 e.2) q=site' root')
    (ha : sumSigned a (site root) p=0) (hb : sumSigned a (advance e.1 e.2) q=0)
    (B Kf Kc Kt : ℕ) (hn:1<n)
    (hlen : ∀ x y j,(path x y j).length≤Kf)
    (hlen' : ∀ x y j,(path' x y j).length≤Kf)
    (hclen : ∀ i,(conn i).length≤Kc)
    (htlen : (p++Sum.inl e.2::q).length≤Kt)
    (hlocal : ∀ f∈crossingReads site site' path path' root left conn (p++Sum.inl e.2::q),
      (∀ i,offsets base f.1 i≤B) ∧ offsets base f.1 f.2+1<n) :
    let R:=crossingReads site site' path path' root left conn (p++Sum.inl e.2::q)
    let P:=axialPatchCurls base R
    let Q:=rootedBond site site' path path' w w' root root' left right conn weight a
    let C:=((Kt:ℝ)+4*(Kf:ℝ)+(Kc:ℝ))*((4*B:ℕ):ℝ)
    (a e)^2≤2*Q^2+2*C^2*curlEnergy a P := by
  classical
  intro R P Q C
  have hR : ∀ f∈R,AxialWitness a (axialPotential a base) base f P (4*B) :=
    fun f hf=>generateAxialWitness a base R B hn hlocal f hf
  have hpath (x y:S) (j:J) : PathIn R Kf (site x) (path x y j) := by
    refine ⟨hlen x y j,?_⟩
    intro f hf
    unfold R crossingReads
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
      (Or.inl (pairRead_mem site path x y j f hf))))))
  have hpath' (x y:T) (j:K) : PathIn R Kf (site' x) (path' x y j) := by
    refine ⟨hlen' x y j,?_⟩
    intro f hf
    unfold R crossingReads
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
      (Or.inr (pairRead_mem site' path' x y j f hf))))))
  have hconn (i:I) : PathIn R Kc (site (left i)) (conn i) := by
    refine ⟨hclen i,?_⟩
    intro f hf
    unfold R crossingReads
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
      (mem_biUnion.mpr ⟨i,mem_univ _,by simpa using hf⟩))))
  have htree : PathIn R Kt (site root) (p++Sum.inl e.2::q) := by
    refine ⟨htlen,?_⟩
    intro f hf
    unfold R crossingReads
    exact mem_union.mpr (Or.inr (by simpa using hf))
  exact crossingPatchGap site site' path path' w w' hw0 hw'0 hw hw' he he'
    root root' left right conn weight hweight0 hweight hc a (axialPotential a base) base e p q
      hp hq ha hb R P (4*B) Kf Kc Kt hR hpath hpath' hconn htree

end XuGap.ActualNativeGeneratedFlatGap851
#print axioms XuGap.ActualNativeGeneratedFlatGap851.pairRead_mem
#print axioms XuGap.ActualNativeGeneratedFlatGap851.generatedCrossingGap
