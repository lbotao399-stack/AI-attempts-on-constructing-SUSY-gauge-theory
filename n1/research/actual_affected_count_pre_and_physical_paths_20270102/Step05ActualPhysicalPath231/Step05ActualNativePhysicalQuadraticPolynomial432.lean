import Step05ActualNativePhysicalQuadraticLeaf432
import Step05ActualNativePriorLeadingLeafPolynomial432

/-! The actual transported curvature quadratic coefficient is its
exact normalized two-numbered basis polarization, with the original
bilinear expansion and no dropped commutator or repeated slot. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
variable {n:ℕ}[NeZero n]
local notation "V"=>RawTopPhysicalPotential432 n
local notation "S"=>RawTopNativePhysicalJetSlot432 n

theorem rawTopNativePhysicalBasisExpansion432(A:V):
    A=∑q:S,(A q.1 q.2)•rawTopNativePhysicalJetBasis432 q:=by
  classical
  funext e c
  rw [Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,rawTopNativePhysicalJetBasis432,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single (e,c)]
  · simp
  · intro q _ hq;simp [Ne.symm hq]
  · simp

theorem rawTopNativePhysicalQuadraticPolarCross432(A:Fin 2→V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalPolarized432 (fun B:V=>rawTopPhysicalCovFaceCoeff432 B x p i j 2 c) A=
      (rawTopNativePhysicalCovFaceTwoCross432 (A 0) (A 1) x p i j c+
        rawTopNativePhysicalCovFaceTwoCross432 (A 1) (A 0) x p i j c)/2:=by
  classical
  have h0:rawTopPhysicalCovFaceCoeff432 (0:V) x p i j 2 c=0:=by
    simpa only [zero_smul,zero_pow (by decide:2≠0),zero_mul] using
      rawTopNativePhysicalCovFaceScale432 0 (A 0) x p i j 2 c
  unfold rawTopNativePhysicalPolarized432
  have hs:(Finset.univ:Finset (Finset (Fin 2)))={∅,{0},{1},{0,1}}:=by decide
  rw [hs,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  have hsum:(fun e a=>∑t∈({0,1}:Finset (Fin 2)),A t e a)=A 0+A 1:=by
    funext e a
    simp [Finset.sum_insert,show (0:Fin 2)≠1 by decide]
  have hEmpty:(fun e a=>∑t∈(∅:Finset (Fin 2)),A t e a)=(0:V):=by funext e a;simp
  rw [hsum,hEmpty]
  dsimp only
  norm_num [h0,Finset.sum_singleton,Finset.card_insert_of_notMem,show (0:Fin 2)∉({1}:Finset (Fin 2)) by decide]
  have h:=rawTopNativePhysicalCovFaceTwoPolar432 (A 0) (A 1) x p i j c
  linarith

theorem rawTopNativePhysicalQuadraticCrossSumL432{Q:Type}(A:Q→V)(B:V)(s:Finset Q)
    (x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalCovFaceTwoCross432 (∑q∈s,A q) B x p i j c=
      ∑q∈s,rawTopNativePhysicalCovFaceTwoCross432 (A q) B x p i j c:=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    simpa only [zero_smul,zero_mul] using rawTopNativePhysicalCovFaceTwoCrossScaleL432 0 B B x p i j c
  | @insert q s hq ih=>
    rw [Finset.sum_insert hq,Finset.sum_insert hq,rawTopNativePhysicalCovFaceTwoCrossAddL432,ih]

theorem rawTopNativePhysicalQuadraticCrossSumR432{Q:Type}(A:V)(B:Q→V)(s:Finset Q)
    (x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalCovFaceTwoCross432 A (∑q∈s,B q) x p i j c=
      ∑q∈s,rawTopNativePhysicalCovFaceTwoCross432 A (B q) x p i j c:=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    simpa only [zero_smul,zero_mul] using rawTopNativePhysicalCovFaceTwoCrossScaleR432 0 A A x p i j c
  | @insert q s hq ih=>
    rw [Finset.sum_insert hq,Finset.sum_insert hq,rawTopNativePhysicalCovFaceTwoCrossAddR432,ih]

theorem rawTopNativePhysicalQuadraticCrossBasis432(A B:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopNativePhysicalCovFaceTwoCross432 A B x p i j c=
      ∑u:S,∑v:S,A u.1 u.2*B v.1 v.2*
        rawTopNativePhysicalCovFaceTwoCross432 (rawTopNativePhysicalJetBasis432 u)
          (rawTopNativePhysicalJetBasis432 v) x p i j c:=by
  let A':=fun u:S=>(A u.1 u.2)•rawTopNativePhysicalJetBasis432 u
  let B':=fun v:S=>(B v.1 v.2)•rawTopNativePhysicalJetBasis432 v
  have hA:A=∑u:S,A' u:=rawTopNativePhysicalBasisExpansion432 A
  have hB:B=∑v:S,B' v:=rawTopNativePhysicalBasisExpansion432 B
  conv_lhs=>rw [hA,hB]
  rw [rawTopNativePhysicalQuadraticCrossSumL432]
  simp_rw [rawTopNativePhysicalQuadraticCrossSumR432]
  unfold A' B'
  simp_rw [rawTopNativePhysicalCovFaceTwoCrossScaleL432,rawTopNativePhysicalCovFaceTwoCrossScaleR432]
  apply Finset.sum_congr rfl;intro u _
  apply Finset.sum_congr rfl;intro v _
  ring

theorem rawTopNativePhysicalQuadraticBasisPolynomial432(A:V)(x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3):
    rawTopPhysicalCovFaceCoeff432 A x p i j 2 c=
      ∑q:Fin 2→S,rawTopNativePhysicalPolarized432
        (fun B:V=>rawTopPhysicalCovFaceCoeff432 B x p i j 2 c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))*∏t:Fin 2,A (q t).1 (q t).2:=by
  classical
  let C:=fun u v:S=>rawTopNativePhysicalCovFaceTwoCross432 (rawTopNativePhysicalJetBasis432 u)
    (rawTopNativePhysicalJetBasis432 v) x p i j c
  let a:=fun u:S=>A u.1 u.2
  let E:(Fin 2→S)≃S×S:={
    toFun:=fun q=>(q 0,q 1)
    invFun:=fun u t=>if t=0 then u.1 else u.2
    left_inv:=by intro q;funext t;fin_cases t <;> simp
    right_inv:=by intro u;rcases u with ⟨u,v⟩;simp}
  have he:=Fintype.sum_equiv E
    (fun q=>rawTopNativePhysicalPolarized432 (fun B:V=>rawTopPhysicalCovFaceCoeff432 B x p i j 2 c)
        (fun t=>rawTopNativePhysicalJetBasis432 (q t))*∏t:Fin 2,A (q t).1 (q t).2)
    (fun v:S×S=>(C v.1 v.2+C v.2 v.1)/2*(a v.1*a v.2))
    (fun q=>by rw [rawTopNativePhysicalQuadraticPolarCross432,Fin.prod_univ_two];rfl)
  rw [he,Fintype.sum_prod_type,←rawTopNativePhysicalCovFaceTwoDiagonal432,rawTopNativePhysicalQuadraticCrossBasis432]
  have hSwap:(∑u:S,∑v:S,C v u*(a u*a v))=∑u:S,∑v:S,C u v*(a u*a v):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro u _
    apply Finset.sum_congr rfl;intro v _
    ring
  have h:(∑u:S,∑v:S,(C u v+C v u)/2*(a u*a v))=
      (∑u:S,∑v:S,C u v*(a u*a v))/2+(∑u:S,∑v:S,C v u*(a u*a v))/2:=by
    simp_rw [Finset.sum_div,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro u _
    apply Finset.sum_congr rfl;intro v _
    ring
  rw [h,hSwap]
  have h0:(∑u:S,∑v:S,A u.1 u.2*A v.1 v.2*
      rawTopNativePhysicalCovFaceTwoCross432 (rawTopNativePhysicalJetBasis432 u) (rawTopNativePhysicalJetBasis432 v) x p i j c)=
      ∑u:S,∑v:S,C u v*(a u*a v):=by
    apply Finset.sum_congr rfl;intro u _
    apply Finset.sum_congr rfl;intro v _
    unfold C a;ring
  rw [h0]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalQuadraticPolarCross432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalQuadraticCrossBasis432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalQuadraticBasisPolynomial432
