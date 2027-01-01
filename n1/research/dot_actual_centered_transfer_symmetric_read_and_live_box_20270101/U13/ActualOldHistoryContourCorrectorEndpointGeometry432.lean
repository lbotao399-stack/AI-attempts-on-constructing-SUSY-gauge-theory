import ActualOldHistoryPhysicalCell432
import ActualOldHistoryFreeEndEndpointGeometry432
import ActualOldHistoryCurrentColumnRouteLift432

/-! Actual compression contour corrector physical index and
route cardinality. For fixed input (or output) and true
coarse Fourier lift, the opposite compression CELL index
injects on the actual endpoint predicate. No physical volume
or signed sum. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)

theorem actualOldCompressionFineSiteCellIndexInjective432:
    Function.Injective (fun i:SpinCompression N M=>
      (actualSpinCompressionFineSite L i,actualSpinCompressionCellIndex L hL i)):=by
  intro i j h
  have hx:=congrArg Prod.fst h
  have hc:=congrArg Prod.snd h
  cases i with
  | inl f=>
    cases j with
    | inl g=>
      apply Sum.inl_injective
      apply Subtype.ext
      apply Prod.ext
      · exact hx
      · have h1:=congrArg (fun p:ActualCellFinePlus L=>p.val.2) (Sum.inl.inj hc)
        exact h1
    | inr g=>cases hc
  | inr f=>
    cases j with
    | inl g=>cases hc
    | inr g=>
      apply Sum.inr_injective
      apply Subtype.ext
      apply Prod.ext
      · exact actualOldFreeEndSmoothRootInjective432 L hL hNM hx
      · exact congrArg Subtype.val (Sum.inr.inj hc)

theorem actualOldCompressionOffsetNatAbs432(i:SpinCompression N M)(j:Fin 4):
    (actualSpinCompressionOffset L hL i j).natAbs≤L/2:=by
  cases i with
  | inl f=>
    unfold actualSpinCompressionOffset actualSpinCompressionCellIndex actualCellCentered
    have hr:(f.val.1 j).val%L<L:=Nat.mod_lt _ hL
    omega
  | inr g=>simp [actualSpinCompressionOffset,actualSpinCompressionCellIndex]

theorem actualOldCompressionCanonicalLength432(i j:SpinCompression N M)(z:LiftVector):
    (canonicalRoute (actualSpinCompressionLift L hL i j z)).length≤
      L*(∑q:Fin 4,(z q).natAbs)+4*L:=by
  rw [canonicalRoute_length]
  calc
    _≤∑q:Fin 4,L*(z q).natAbs+L/2+L/2:=by
      apply Finset.sum_le_sum
      intro q _
      unfold actualSpinCompressionLift
      calc
        _≤((L:ℤ)*z q+actualSpinCompressionOffset L hL j q).natAbs+
            (actualSpinCompressionOffset L hL i q).natAbs:=Int.natAbs_sub_le _ _
        _≤_:=by
          apply Nat.add_le_add
          · apply Int.natAbs_add_le.trans
            rw [Int.natAbs_mul,Int.natAbs_natCast]
            exact Nat.add_le_add_left (actualOldCompressionOffsetNatAbs432 L hL j q) _
          · exact actualOldCompressionOffsetNatAbs432 L hL i q
    _≤_:=by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      omega

def actualOldCompressionEndpointOK432(i j:SpinCompression N M)(z:LiftVector):Prop:=
  actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite L i)
    (canonicalRoute (actualSpinCompressionLift L hL i j z))=
      actualSpinCompressionFineSite L j

theorem actualOldCompressionTargetCellInjective432(i:SpinCompression N M)(z:LiftVector):
    Set.InjOn (actualSpinCompressionCellIndex L hL)
      {j:SpinCompression N M|actualOldCompressionEndpointOK432 L hL i j z}:=by
  intro x hx y hy hc
  have he:actualSpinCompressionLift L hL i x z=actualSpinCompressionLift L hL i y z:=by
    funext q
    unfold actualSpinCompressionLift actualSpinCompressionOffset
    rw [hc]
  unfold actualOldCompressionEndpointOK432 at hx hy
  rw [he] at hx
  exact actualOldCompressionFineSiteCellIndexInjective432 L hL hNM (Prod.ext (hx.symm.trans hy) hc)

theorem actualOldCompressionSourceCellInjective432(j:SpinCompression N M)(z:LiftVector):
    Set.InjOn (actualSpinCompressionCellIndex L hL)
      {i:SpinCompression N M|actualOldCompressionEndpointOK432 L hL i j z}:=by
  intro x hx y hy hc
  have he:actualSpinCompressionLift L hL x j z=actualSpinCompressionLift L hL y j z:=by
    funext q
    unfold actualSpinCompressionLift actualSpinCompressionOffset
    rw [hc]
  unfold actualOldCompressionEndpointOK432 at hx hy
  rw [he] at hx
  obtain ⟨u,hu,huniq⟩:=actualOldHistoryRouteEndSourceUnique432 (actualSpinCompressionFineSite L j)
    (canonicalRoute (actualSpinCompressionLift L hL y j z))
  exact actualOldCompressionFineSiteCellIndexInjective432 L hL hNM
    (Prod.ext ((huniq _ hx).trans (huniq _ hy).symm) hc)

end
end Step17Source.Occupied.Marked
