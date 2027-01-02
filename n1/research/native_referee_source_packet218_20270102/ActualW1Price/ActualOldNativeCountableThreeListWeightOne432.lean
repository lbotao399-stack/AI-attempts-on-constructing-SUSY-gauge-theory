import ActualOldNativeFirstPhysicalFixedObserver432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedComponentIntegrated851
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option quotPrecheck false
namespace ActualCountableColorPath
variable {I J K Read:Type}
def WeightOne432(A:ActualCountableColorPath I J Read):Prop:=∀i j p,1≤A.weight i j p
theorem weightOneZero432:WeightOne432 (zero:ActualCountableColorPath I J Read):=by intro i j p; exact Empty.elim p
theorem weightOneOne432 [DecidableEq I]:WeightOne432 (one:ActualCountableColorPath I I Read):=by intro i j p; exact le_rfl
theorem weightOneMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (hA:WeightOne432 A)(hB:WeightOne432 B):WeightOne432 (A.mul B):=
  fun i j p=>one_le_mul_of_one_le_of_one_le (hA i p.1 p.2.1) (hB p.1 j p.2.2)
theorem weightOneAdd432(A B:ActualCountableColorPath I J Read)(hA:WeightOne432 A)(hB:WeightOne432 B):
    WeightOne432 (A.add B):=by
  intro i j p
  cases p with
  | inl p=>exact hA i j p
  | inr p=>exact hB i j p
theorem weightOneAdj432(A:ActualCountableColorPath I J Read)(hA:WeightOne432 A):WeightOne432 A.adj:=fun i j p=>hA j i p
theorem weightOneScale432(z:ℂ)(A:ActualCountableColorPath I J Read)(hA:WeightOne432 A):WeightOne432 (A.scale z):=hA
theorem weightOneCol432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath I K Read)
    (hA:WeightOne432 A)(hB:WeightOne432 B):WeightOne432 (A.col B):=by
  intro i j p
  cases j with
  | inl j=>exact hA i j p
  | inr j=>exact hB i j p
theorem weightOneRow432(A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read)
    (hA:WeightOne432 A)(hB:WeightOne432 B):WeightOne432 (A.row B):=by
  intro i j p
  cases i with
  | inl i=>exact hA i j p
  | inr i=>exact hB i j p
theorem weightOneLeft432(A:ActualCountableColorPath (I⊕J) K Read)(hA:WeightOne432 A):WeightOne432 A.left:=
  fun i j p=>hA (.inl i) j p
theorem weightOneRight432(A:ActualCountableColorPath (I⊕J) K Read)(hA:WeightOne432 A):WeightOne432 A.right:=
  fun i j p=>hA (.inr i) j p
theorem weightOnePow432 [DecidableEq I](A:ActualCountableColorPath I I Read)(hA:WeightOne432 A)(k:ℕ):WeightOne432 (A.pow k):=by
  induction k with
  | zero=>exact weightOneOne432
  | succ k ih=>exact weightOneMul432 _ _ hA ih
theorem weightOneSeries432(c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read)(hA:∀k,WeightOne432 (A k)):
    WeightOne432 (series c A):=fun i j p=>hA p.1 i j p.2
end ActualCountableColorPath
open ActualCountableColorPath
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

theorem actualColorAFWeightOne432(S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (hS:WeightOne432 S)(z:ℂ):WeightOne432 (actualOldNativeColorAF432 S z):=by
  intro i j p
  cases i with
  | inl i=>exact le_rfl
  | inr i=>exact hS j i.val p
theorem actualColorAGWeightOne432(S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (hS:WeightOne432 S)(z:ℂ):WeightOne432 (actualOldNativeColorAG432 S z):=by
  intro i j p
  cases i with
  | inl i=>exact hS i.val j p
  | inr i=>exact le_rfl
theorem actualColorSpinBlockWeightOne432(T:Matrix (Fin 4) (Fin 4) ℂ):
    WeightOne432 (actualOldNativeColorSpinBlock432 (n:=n) (Read:=Read) T):=
  fun i j p=>le_rfl

theorem actualColorGramWeightOne432
    (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
    (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)(z:ℂ)
    (hS:WeightOne432 S)(hP:WeightOne432 P)(hB:WeightOne432 B)(hH:WeightOne432 H):
    WeightOne432 (actualOldNativeColorGram432 S P B H z):=by
  let hRF:=weightOneMul432 _ _ (actualColorAFWeightOne432 S hS z) hB
  let hRFs:=weightOneAdj432 _ (weightOneMul432 _ _ (actualColorAFWeightOne432 S hS (star z)) hB)
  let hRG:=actualColorAGWeightOne432 S hS z
  let hRGs:=weightOneAdj432 _ (actualColorAGWeightOne432 S hS (star z))
  let hHc:=weightOneAdd432 _ _ weightOneOne432 (weightOneScale432 (-1) H hH)
  exact weightOneAdd432 _ _ (weightOneMul432 _ _ (weightOneMul432 _ _ hRF hP) hRFs)
    (weightOneMul432 _ _ (weightOneMul432 _ _ hRG hHc) hRGs)

theorem actualColorKTWeightOne432
    (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
    (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
    (Zinv:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read)(z:ℂ)
    (hS:WeightOne432 S)(hP:WeightOne432 P)(hB:WeightOne432 B)(hH:WeightOne432 H)(hZ:WeightOne432 Zinv):
    WeightOne432 (actualOldNativeColorKT432 S P B H Zinv z):=by
  let hRFs:=weightOneAdj432 _ (weightOneMul432 _ _ (actualColorAFWeightOne432 S hS (star z)) hB)
  let hRGs:=weightOneAdj432 _ (actualColorAGWeightOne432 S hS (star z))
  let hHc:=weightOneAdd432 _ _ weightOneOne432 (weightOneScale432 (-1) H hH)
  exact weightOneRow432 _ _ (weightOneMul432 _ _ (weightOneMul432 _ _ hP hRFs) hZ)
    (weightOneMul432 _ _ (weightOneMul432 _ _ hHc hRGs) hZ)
def ActualNinePrimitiveWeightOne432(W:ActualOldNativePhysicalWickPrimitiveBank432 n m Read):Prop:=
  WeightOne432 W.Pplus ∧ WeightOne432 W.J ∧ WeightOne432 W.Pminus ∧ WeightOne432 W.P ∧ WeightOne432 W.Pc ∧
  WeightOne432 W.M0 ∧ WeightOne432 W.Mc ∧ WeightOne432 W.Ep ∧ WeightOne432 W.Eh

theorem actualColorDistinctP1WeightOne432
    (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (B P0 P1:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
    (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
    (KT:ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read)
    (z:ℂ)(hS:WeightOne432 S)(hB:WeightOne432 B)(hP1:WeightOne432 P1)(hH:WeightOne432 H)(hKT:WeightOne432 KT):
    ActualNinePrimitiveWeightOne432 (actualOldNativeBuildDistinctP1Wick432 S B P0 P1 H KT z):=by
  unfold ActualNinePrimitiveWeightOne432 actualOldNativeBuildDistinctP1Wick432
  dsimp only
  refine ⟨?_,?_,?_,hP1,?_,?_,?_,?_,?_⟩
  · exact actualColorSpinBlockWeightOne432 _
  · exact actualColorSpinBlockWeightOne432 _
  · exact actualColorSpinBlockWeightOne432 _
  · exact weightOneAdd432 _ _ weightOneOne432 (weightOneScale432 (-1) P1 hP1)
  · exact weightOneMul432 _ _ (weightOneMul432 _ _ hB (weightOneLeft432 _ hKT))
      (actualColorAFWeightOne432 S hS z)
  · exact weightOneAdd432 _ _ weightOneOne432 (weightOneScale432 (-1) _
      (weightOneMul432 _ _ (weightOneMul432 _ _ hB (weightOneLeft432 _ hKT))
        (actualColorAFWeightOne432 S hS z)))
  · exact weightOneMul432 _ _ (weightOneRight432 _ hKT) (actualColorAFWeightOne432 S hS z)
  · exact weightOneMul432 _ _ (weightOneMul432 _ _ (weightOneMul432 _ _ hB (weightOneLeft432 _ hKT))
      (actualColorAGWeightOne432 S hS z)) hH
#print axioms actualColorGramWeightOne432
#print axioms actualColorKTWeightOne432
#print axioms actualColorDistinctP1WeightOne432
end
end Step17Source.Occupied.Marked
