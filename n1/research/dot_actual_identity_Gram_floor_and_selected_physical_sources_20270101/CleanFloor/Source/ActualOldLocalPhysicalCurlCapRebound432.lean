import ActualOldLocalPatchAxialResidualRebound432

/-! Actual finite physical square-energy bound for the local path-edit
program. Ordered axes of every true prefix square are retained; the
same-direction square is zero. A finite positive face bank can supply
the cap, without assuming pointwise global weak links. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativePathEdit948
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldLocalCurlEnergy432(A:Cochain n)(P:Finset (Site n × Fin 4 × Fin 4)):ℝ:=
  ∑ p∈P, (curl A p.1 p.2.1 p.2.2)^2

theorem actualOldLocalCurlEnergy_nonneg432(A:Cochain n)(P:Finset (Site n × Fin 4 × Fin 4)):
  0≤actualOldLocalCurlEnergy432 A P:=by
  unfold actualOldLocalCurlEnergy432
  positivity

theorem actualOldLocalCurlPrefixCap432(A:Cochain n)(P:Finset (Site n × Fin 4 × Fin 4))
    (root:Site n)(R:ℕ)
    (hRead:∀a:List Step,a.length≤R→∀s t:Step,
      (actualLinearSquareBase432 (endSigned root a) s t,
       actualLinearSquareAxis432 s,actualLinearSquareAxis432 t)∈P):
    ActualLocalPrefixSquareCap432 A root R (Real.sqrt (actualOldLocalCurlEnergy432 A P)):=by
  intro a ha s t
  rw [actualLinearSignedSquare_absCurl432]
  have hm:=hRead a ha s t
  have hsq: (curl A (actualLinearSquareBase432 (endSigned root a) s t)
    (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t))^2≤
      actualOldLocalCurlEnergy432 A P:=by
    unfold actualOldLocalCurlEnergy432
    exact Finset.single_le_sum (f:=fun p:Site n × Fin 4 × Fin 4=>(curl A p.1 p.2.1 p.2.2)^2)
      (fun p _=>sq_nonneg _) hm
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- A physical *positive* two-axis face bank suffices; no repeated
orientation charge. Same-axis swaps vanish and reversed axes negate
the native curl at the very same positive base. -/
theorem actualOldLocalPositiveCurlPrefixCap432(A:Cochain n)(P:Finset (Site n × Fin 4 × Fin 4))
    (root:Site n)(R:ℕ)
    (hRead:∀a:List Step,a.length≤R→∀s t:Step,
      actualLinearSquareAxis432 s≠actualLinearSquareAxis432 t→
      (actualLinearSquareBase432 (endSigned root a) s t,
       min (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t),
       max (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t))∈P):
    ActualLocalPrefixSquareCap432 A root R (Real.sqrt (actualOldLocalCurlEnergy432 A P)):=by
  intro a ha s t
  rw [actualLinearSignedSquare_absCurl432]
  let x:=actualLinearSquareBase432 (endSigned root a) s t
  let j:=actualLinearSquareAxis432 s
  let k:=actualLinearSquareAxis432 t
  change |curl A x j k|≤_
  rcases lt_trichotomy j k with h|h|h
  · have hm:=hRead a ha s t (ne_of_lt h)
    change (x,min j k,max j k)∈P at hm
    rw [min_eq_left h.le,max_eq_right h.le] at hm
    have hsq:(curl A x j k)^2≤actualOldLocalCurlEnergy432 A P:=by
      unfold actualOldLocalCurlEnergy432
      exact Finset.single_le_sum (f:=fun p:Site n × Fin 4 × Fin 4=>(curl A p.1 p.2.1 p.2.2)^2)
        (fun p _=>sq_nonneg _) hm
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  · rw [h]
    have hz:curl A x k k=0:=by unfold curl; ring
    rw [hz,abs_zero]
    positivity
  · have hm:=hRead a ha s t (ne_of_gt h)
    change (x,min j k,max j k)∈P at hm
    rw [min_eq_right h.le,max_eq_left h.le] at hm
    have hsq:(curl A x k j)^2≤actualOldLocalCurlEnergy432 A P:=by
      unfold actualOldLocalCurlEnergy432
      exact Finset.single_le_sum (f:=fun p:Site n × Fin 4 × Fin 4=>(curl A p.1 p.2.1 p.2.2)^2)
        (fun p _=>sq_nonneg _) hm
    have hn:curl A x j k=-(curl A x k j):=by unfold curl; ring
    rw [hn,abs_neg,←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalCurlPrefixCap432
#print axioms Step17Source.Occupied.Marked.actualOldLocalPositiveCurlPrefixCap432
