import ActualCrossPrimaryRatioReplayJan02
import ActualFirstWindowDeterminantNumericalRole432

/-! Actual original paired local log and ordered determinant
tail coefficients under cross-primary full physical row
replay on the genuinely registered patches. No cyclic shift
of the R root, no replacing flat by independent fit. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalWindowResidual851 XuGap.ActualPrincipalGramSpectral851 Matrix
open scoped BigOperators Matrix
open MeasureTheory
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]
variable (A A':Matrix G G ℝ)(O:NativeWindowRoster G)(P:Finset G)
variable (hA:∀i∈P,∀u∈O.patch i,∀v∈O.patch i,A u v=A' u v)

/-- Unsymmetrized resolvent defect at the true right window.
The full matrix-product sum reduces exactly to that window
via the original actualProductColumn, not a global inverse. -/
theorem actualCrossWindowDefectEntryJan02(i x:G)(hi:i∈P)(u:ℝ)
    (hrow:∀k∈O.patch i,A x k=A' x k):
    actualDefect A O u x i=actualDefect A' O u x i:=by
  unfold actualDefect
  rw [Matrix.sub_apply,Matrix.sub_apply,actualProductColumn,actualProductColumn]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hg:actualLocalGram A O u i=actualLocalGram A' O u i:=by
    ext a b
    simp [actualLocalGram,actualWindow,NativeWindowRoster.embed,hA i hi a a.property b b.property]
  simp [hg,hrow k k.property]

/-- The actual ordered product retains original i→x
start, all intermediate colors and terminal i. -/
theorem actualCrossWindowOrderedWordJan02(T T':Matrix G G ℝ)
    (i j:G)(k:ℕ)(w:Fin k→G)
    (h:∀a b,(a,b)∈List.zip (i::List.ofFn w) (List.ofFn w++[j])→T a b=T' a b):
    actualWindowOrderedWord432 T i j k w=actualWindowOrderedWord432 T' i j k w:=by
  induction k generalizing i w with
  | zero=>exact h i j (by simp)
  | succ k ih=>
    simp only [actualWindowOrderedWord432]
    rw [h i (w 0) (by rw [List.ofFn_succ];simp)]
    apply congrArg (T' i (w 0)* ·)
    apply ih (w 0) (fun a=>w a.succ)
    intro a b hab
    apply h a b
    rw [List.ofFn_succ]
    simp only [List.cons_append,List.zip_cons_cons,List.mem_cons]
    exact Or.inr hab

theorem actualCrossWindowResolventWordJan02(i x:G)(k:ℕ)(w:Fin k→G)(u:ℝ)
    (hx:x∈P)
    (h:∀a b,(a,b)∈List.zip (x::List.ofFn w) (List.ofFn w++[i])→
      b∈P∧∀p∈O.patch b,A a p=A' a p):
    actualFirstWindowResolventWord432 A O u i x k w=
      actualFirstWindowResolventWord432 A' O u i x k w:=by
  unfold actualFirstWindowResolventWord432
  rw [actualRatioRtildeLocalJan02 A A' O P hA x hx u i]
  apply congrArg (actualRtilde A' O u i x* ·)
  apply actualCrossWindowOrderedWordJan02
  intro a b hab
  exact actualCrossWindowDefectEntryJan02 A A' O P hA b a (h a b hab).1 u (h a b hab).2

/-- Pair the true original selected and flat own-window
resolver, compare pointwise for all positive u before one
log integral. The flat base uses original separate full
structural flat registry, never the current active mask. -/
theorem actualCrossPairedWindowLogJan02(Af Af':Matrix G G ℝ)
    (Of:NativeWindowRoster G)(Pf:Finset G)
    (hAf:∀i∈Pf,∀x∈Of.patch i,∀y∈Of.patch i,Af x y=Af' x y)
    (i:G)(hi:i∈P)(hif:i∈Pf):
    actualFirstWindowPairedLocalLog432 A Af O Of i=
      actualFirstWindowPairedLocalLog432 A' Af' O Of i:=by
  unfold actualFirstWindowPairedLocalLog432
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [actualRatioRtildeLocalJan02 A A' O P hA i hi u i,
      actualRatioRtildeLocalJan02 Af Af' Of Pf hAf i hif u i]

/-- Exact signed window tail at one literal physical root.
The original single resolvent integration and n-dependent
coefficient have no outside field dependence. -/
theorem actualCrossWindowTailIntegralJan02(i x:G)(k:ℕ)(w:Fin k→G)
    (hx:x∈P)
    (h:∀a b,(a,b)∈List.zip (x::List.ofFn w) (List.ofFn w++[i])→
      b∈P∧∀p∈O.patch b,A a p=A' a p):
    (∫u in Set.Ioi (0:ℝ),actualFirstWindowResolventWord432 A O u i x k w)=
      ∫u in Set.Ioi (0:ℝ),actualFirstWindowResolventWord432 A' O u i x k w:=by
  apply integral_congr_ae
  filter_upwards with u
  exact actualCrossWindowResolventWordJan02 A A' O P hA i x k w u hx h

/-- Symmetrized covariance tail uses the same one genuine
Gram-neighbor layer for every cyclic left physical root.
No flat covariance tail or shifted trace root is introduced. -/
theorem actualCrossCovarianceTailWordJan02(N:G→Finset G)(Q:Finset G)
    (hOutside:∀q∈Q,∀k,k∉N q→A q k=0∧A' q k=0)
    (hNeighbors:∀q∈Q,N q⊆P)
    (hEntries:∀q∈Q,∀k∈N q,A q k=A' q k)
    (i:G)(k:ℕ)(w:Fin k→G)
    (hq:∀a b,(a,b)∈List.zip (i::List.ofFn w) (List.ofFn w++[i])→a∈Q∧b∈P):
    actualWindowOrderedWord432 (A*actualSymCovariance A O-1) i i k w=
      actualWindowOrderedWord432 (A'*actualSymCovariance A' O-1) i i k w:=by
  apply actualCrossWindowOrderedWordJan02
  intro a b h
  exact actualRatioDefectLocalJan02 A A' O N P hA Q hOutside hNeighbors hEntries
    a b (hq a b h).1 (hq a b h).2

end
end Step17Source.Occupied.Marked
