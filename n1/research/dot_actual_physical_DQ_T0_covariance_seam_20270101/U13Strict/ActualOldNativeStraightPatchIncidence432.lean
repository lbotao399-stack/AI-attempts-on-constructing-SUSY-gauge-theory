import ActualOldNativeRawSelectedPredictorFromL1432
import ActualOldNativeCenteredForestCoordinateCore432

/-! Actual full same-labeled straight connector L1 incidence.
For each step k, positive stored translation is injective on the
original physical patch, so the actual complete positive read set
costs at most L times. No periodic shortest path substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]

def actualOldNativeStraightRead432(site:I→Site n)(i:Fin 4)(k:ℕ)(x:I):Link n:=
  (endSigned (site x) (List.replicate k (.inl i)),i)

theorem actualOldNativeStraightShiftInjective432(i:Fin 4)(k:ℕ):
    Function.Injective (fun x:Site n=>endSigned x (List.replicate k (.inl i))):=by
  intro x y h
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 x j=actualOldNativeCoord432 y j
  have hh:=congrArg (fun u=>actualOldNativeCoord432 u j) h
  simp only [actualOldNativeCoordEndSigned432] at hh
  exact add_right_cancel hh

theorem actualOldNativeStraightReadInjective432(site:I→Site n)(hSite:Function.Injective site)(i:Fin 4)(k:ℕ):
    Function.Injective (actualOldNativeStraightRead432 site i k):=by
  intro x y h
  exact hSite (actualOldNativeStraightShiftInjective432 i k (congrArg Prod.fst h))

def actualOldNativeStraightReadSet432(site:I→Site n)(L:ℕ)(i:Fin 4):Finset (Link n):=by
  classical exact Finset.univ.biUnion (fun k:Fin L=>Finset.univ.image (actualOldNativeStraightRead432 site i k.val))

theorem actualOldNativeStraightPathChordSum432(U:Config n)(x:Site n)(i:Fin 4)(L:ℕ):
    chord (signedTransport U x (List.replicate L (.inl i)))≤
      ∑k:Fin L,chord (U (endSigned x (List.replicate k.val (.inl i)),i)):=by
  induction L generalizing x with
  | zero=>
    simp only [List.replicate_zero,signedTransport,Finset.univ_eq_empty,Finset.sum_empty]
    unfold chord traceReal
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  | succ L ih=>
    rw [List.replicate_succ,signedTransport,Fin.sum_univ_succ]
    have h:=nativeChordMul (U (x,i)) (signedTransport U (advance x i) (List.replicate L (.inl i)))
    refine h.trans ?_
    have hh:=ih (advance x i)
    simpa [stepUnit,stepEnd,endSigned,List.replicate_succ] using add_le_add_left hh (chord (U (x,i)))

theorem actualOldNativeStraightPatchChordIncidence432(U:Config n)(site:I→Site n)
    (hSite:Function.Injective site)(L:ℕ)(i:Fin 4):
    (∑x:I,chord (signedTransport U (site x) (List.replicate L (.inl i))))≤
      (L:ℝ)*∑e∈actualOldNativeStraightReadSet432 site L i,chord (U e):=by
  classical
  calc
    _≤∑x:I,∑k:Fin L,chord (U (actualOldNativeStraightRead432 site i k.val x)):=
      Finset.sum_le_sum (fun x _=>actualOldNativeStraightPathChordSum432 U _ i L)
    _=∑k:Fin L,∑x:I,chord (U (actualOldNativeStraightRead432 site i k.val x)):=Finset.sum_comm
    _≤∑_k:Fin L,∑e∈actualOldNativeStraightReadSet432 site L i,chord (U e):=by
      apply Finset.sum_le_sum
      intro k _
      have he:(∑x:I,chord (U (actualOldNativeStraightRead432 site i k.val x)))=
          ∑e∈Finset.univ.image (actualOldNativeStraightRead432 site i k.val),chord (U e):=by
        rw [Finset.sum_image]
        exact fun _ _ _ _ h=>actualOldNativeStraightReadInjective432 site hSite i k.val h
      rw [he]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,he⟩
      · intro e _ _
        exact Real.sqrt_nonneg _
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStraightPatchChordIncidence432
