import ActualOldHistoryBandCapEntryPrice432

/-! Actual native row/column per numbered displacement/order.
The endpoint test has exactly one target (one source in the
column), even on a small period; no factor physical volume.
Use the literal original cumulative Fourier coefficient and
cap, not an unrelated dense row. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)

/-- Actual route is translation by its lifted net displacement
in the periodic lattice, not a shortest-path choice. -/
theorem actualOldHistoryRouteEndTranslation432(x y:Paper.Lattice N)(p:List Step):
    actualOccupiedPaperRouteEnd (x+y) p=x+actualOccupiedPaperRouteEnd y p:=by
  induction p generalizing y with
  | nil=>rfl
  | cons h p ih=>
    simp only [actualOccupiedPaperRouteEnd]
    have he:actualOccupiedPaperEnd (x+y) h=x+actualOccupiedPaperEnd y h:=by
      cases h <;> simp [actualOccupiedPaperEnd,add_assoc,sub_eq_add_neg]
    rw [he,ih]

theorem actualOldHistoryRouteEndInjective432(p:List Step):
    Function.Injective (fun x:Paper.Lattice N=>actualOccupiedPaperRouteEnd x p):=by
  intro x y h
  have h1:=actualOldHistoryRouteEndTranslation432 x 0 p
  have h2:=actualOldHistoryRouteEndTranslation432 y 0 p
  simp at h1 h2
  rw [h1,h2] at h
  exact add_right_cancel h

theorem actualOldHistoryTransportRowOnePath432
    (i:SpinSite N)(p:ActualOccupiedFourierPath)(c d:Fin 3)(C:ℝ)(hC:0≤C)
    (hFourier:∀β,‖actualOldHistoryBandFourier432 hs p.1 i.2 β‖≤C)
    (hAP:‖actualOccupiedPaperAP cut i.1 (actualOccupiedOrderedRoute p.1 p.2)‖=1)
    (hAd:‖Paper.adjoint (actualOccupiedPaperTransport U i.1
      (actualOccupiedOrderedRoute p.1 p.2)) c d‖≤1):
    (∑j:SpinSite N,‖(actualOldHistoryBandTransportBank432 hs U cut r stride a).coeff i j p c d‖*
      (actualOldHistoryBandTransportBank432 hs U cut r stride a).weight i j p)≤
      4*(C/24)*Real.exp (a*stride*(actualOccupiedOrderedRoute p.1 p.2).length):=by
  classical
  let dest:=actualOccupiedPaperRouteEnd i.1 (actualOccupiedOrderedRoute p.1 p.2)
  let w:=Real.exp (a*stride*(actualOccupiedOrderedRoute p.1 p.2).length)
  calc
    _≤∑j:SpinSite N,if j.1=dest then (C/24)*w else 0:=by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj:j.1=dest
      · have he:dest=j.1:=hj.symm
        simp only [actualOldHistoryBandTransportBank432,actualOldHistoryBandBlockCoeff432,dest] at he
        simp [actualOldHistoryBandTransportBank432,actualOldHistoryBandBlockCoeff432,hj,
          ←he,w,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,hAP]
        exact mul_le_mul_of_nonneg_right (by
          calc
            ‖actualOldHistoryBandFourier432 hs p.1 i.2 j.2‖/24*
              ‖Paper.adjoint (actualOccupiedPaperTransport U i.1
                (actualOccupiedOrderedRoute p.1 p.2)) c d‖≤
              ‖actualOldHistoryBandFourier432 hs p.1 i.2 j.2‖/24:=
                mul_le_of_le_one_right (by positivity) hAd
            _≤C/24:=div_le_div_of_nonneg_right (hFourier j.2) (by norm_num)) (Real.exp_nonneg _)
      · simp [actualOldHistoryBandTransportBank432,actualOldHistoryBandBlockCoeff432,dest,hj,ne_comm]
    _=_:=by
      rw [Fintype.sum_prod_type]
      simp [dest,w,mul_assoc]

/-- Fixed column terminal j carries precisely the same
one-source property; the literal inverse of route translation
exists on the finite lattice by injectivity. -/
theorem actualOldHistoryRouteEndSourceUnique432(j:Paper.Lattice N)(p:List Step):
    ∃!x:Paper.Lattice N,actualOccupiedPaperRouteEnd x p=j:=by
  have hI:=actualOldHistoryRouteEndInjective432 (N:=N) p
  obtain ⟨x,hx⟩:=(Finite.injective_iff_surjective.mp hI) j
  exact ⟨x,hx,fun y hy=>hI (hy.trans hx.symm)⟩

end Step17Source.Occupied.Marked
