import ActualOldNativeDetWordFormulaLocal432
import ActualOldNativeRatioSparseGramCov432
/-! Fixed determinant label potential guard uses every consecutive
original cyclic read pair, independent of field values. A failed
geometric guard forces the corresponding original coefficient to zero
for every field, before evaluating any numerical integral. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
def actualOldNativeDetOrderedPairGuard432(d:G→G→ℝ)(R:ℝ)(i j:G):
    (k:ℕ)→(Fin k→G)→Prop
  | 0,_=>d i j≤R
  | k+1,w=>d i (w 0)≤R∧actualOldNativeDetOrderedPairGuard432 d R (w 0) j k (fun a=>w a.succ)
theorem actualOldNativeDetOrderedWordOutsideGuard432(T:Matrix G G ℝ)(d:G→G→ℝ)(R:ℝ)
    (hT:∀i j,R<d i j→T i j=0)(i j:G)(k:ℕ)(w:Fin k→G)
    (h:¬actualOldNativeDetOrderedPairGuard432 d R i j k w):actualWindowOrderedWord432 T i j k w=0:=by
  induction k generalizing i with
  | zero=>exact hT i j (lt_of_not_ge h)
  | succ k ih=>
    rw [actualWindowOrderedWord432]
    by_cases h0:d i (w 0)≤R
    · have htail:¬actualOldNativeDetOrderedPairGuard432 d R (w 0) j k (fun a=>w a.succ):=fun hh=>h ⟨h0,hh⟩
      rw [ih (w 0) (fun a=>w a.succ) htail,mul_zero]
    · rw [hT i (w 0) (lt_of_not_ge h0),zero_mul]
variable {E:Type}[Fintype E][DecidableEq E]
local notation "Col"=>E×Fin 3
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 E
def actualOldNativeDetPotentialGuard432(d:Col→Col→ℝ)(R S:ℝ):Label→Prop
  | .localPair _=>True
  | .windowTail _ i x k w=>d i x≤S∧actualOldNativeDetOrderedPairGuard432 d (R+S) x i k w
  | .covarianceTail i k w=>actualOldNativeDetOrderedPairGuard432 d (R+S) i i k w

theorem actualOldNativeDetPotentialGuardZero432(A Aflat:Matrix Col Col ℝ)(O Oflat:NativeWindowRoster Col)
    (d:Col→Col→ℝ)(R S:ℝ)
    (hR:∀(ref:Bool)(u:ℝ)(i j:Col),S<d i j→actualRtilde (if ref then Aflat else A) (if ref then Oflat else O) u i j=0)
    (hE:∀(ref:Bool)(u:ℝ)(i j:Col),R+S<d i j→actualDefect (if ref then Aflat else A) (if ref then Oflat else O) u i j=0)
    (hC:∀i j,R+S<d i j→(A*actualSymCovariance A O-1) i j=0)
    (l:Label)(h:¬actualOldNativeDetPotentialGuard432 d R S l):
    actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat l=0:=by
  cases l with
  | localPair e=>exact False.elim (h trivial)
  | covarianceTail i k w=>
    change (-(-1:ℝ)^k/(2*((k+1:ℕ):ℝ)))*actualWindowOrderedWord432 (A*actualSymCovariance A O-1) i i k w=0
    rw [actualOldNativeDetOrderedWordOutsideGuard432 _ d (R+S) hC i i k w h,mul_zero]
  | windowTail ref i x k w=>
    have hz(u:ℝ):actualFirstWindowResolventWord432 (if ref then Aflat else A) (if ref then Oflat else O) u i x k w=0:=by
      unfold actualFirstWindowResolventWord432
      by_cases hx:d i x≤S
      · have htail:¬actualOldNativeDetOrderedPairGuard432 d (R+S) x i k w:=fun hh=>h ⟨hx,hh⟩
        rw [actualOldNativeDetOrderedWordOutsideGuard432 _ d (R+S) (hE ref u) x i k w htail,mul_zero]
      · rw [hR ref u i x (lt_of_not_ge hx),zero_mul]
    change ((if ref then (1:ℝ) else -1)*(-1)^(k+1)/2)*(∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 (if ref then Aflat else A) (if ref then Oflat else O) u i x k w)=0
    simp_rw [hz,integral_zero,mul_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetOrderedWordOutsideGuard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetPotentialGuardZero432
