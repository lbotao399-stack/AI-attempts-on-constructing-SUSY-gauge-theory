import ActualOldOrdinaryOriginalContourCorrectorBank432
/-! Literal actual mixed physical target/source endpoint cardinal
at fixed displacement and complete weighted row-column sum.
No physical volume. Same old bank, no independent path roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
theorem actualOldOrdinaryOriginalContourCellCard432(L:ℕ):Fintype.card (ActualOldOrdinaryCompression432 L)≤4*L^4+4:=by
  unfold ActualOldOrdinaryCompression432
  rw [Fintype.card_sum]
  have hp:Fintype.card (ActualOldOrdinaryFinePlus432 L)≤Fintype.card (ActualOldOrdinaryFineSpin432 L):=Fintype.card_subtype_le _
  have hm:Fintype.card ActualOldOrdinaryCoarseMinus432≤Fintype.card (Fin 4):=Fintype.card_subtype_le _
  simp [ActualOldOrdinaryFineSpin432,HistAlias,Fintype.card_fun,Fintype.card_prod,mul_comm] at hp
  simpa using Nat.add_le_add hp hm
theorem actualOldOrdinaryOriginalContourTargetCard432(N M L:ℕ)[NeZero N][NeZero M](hL:0<L)(hNM:N=L*M)
    (i:ActualOldOrdinaryPhysicalCompression432 N M)(d:LiftVector):
    ((Finset.univ:Finset (ActualOldOrdinaryPhysicalCompression432 N M)).filter
      (fun j=>actualOldOrdinaryOriginalContourEndpoint432 N M L hL i j d)).card≤4*L^4+4:=by
  classical
  let S:=((Finset.univ:Finset (ActualOldOrdinaryPhysicalCompression432 N M)).filter
      (fun j=>actualOldOrdinaryOriginalContourEndpoint432 N M L hL i j d))
  have hi:Set.InjOn (actualOldOrdinaryOriginalContourCellIndex432 N M L hL) ↑S:=by
    intro x hx y hy h
    exact actualOldOrdinaryOriginalContourTargetInjective432 N M L hL hNM i d
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
  exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
    (by simpa using actualOldOrdinaryOriginalContourCellCard432 L)
theorem actualOldOrdinaryOriginalContourSourceCard432(N M L:ℕ)[NeZero N][NeZero M](hL:0<L)(hNM:N=L*M)
    (j:ActualOldOrdinaryPhysicalCompression432 N M)(d:LiftVector):
    ((Finset.univ:Finset (ActualOldOrdinaryPhysicalCompression432 N M)).filter
      (fun i=>actualOldOrdinaryOriginalContourEndpoint432 N M L hL i j d)).card≤4*L^4+4:=by
  classical
  let S:=((Finset.univ:Finset (ActualOldOrdinaryPhysicalCompression432 N M)).filter
      (fun i=>actualOldOrdinaryOriginalContourEndpoint432 N M L hL i j d))
  have hi:Set.InjOn (actualOldOrdinaryOriginalContourCellIndex432 N M L hL) ↑S:=by
    intro x hx y hy h
    exact actualOldOrdinaryOriginalContourSourceInjective432 N M L hL hNM j d
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
  exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
    (by simpa using actualOldOrdinaryOriginalContourCellCard432 L)

theorem actualOldOrdinaryOriginalCorrectorCompletePrice432{Read:Type}(N M:ℕ)[NeZero N][NeZero M]
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(hNM:N=s.L*M)
    (ζ:ℂ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(ha:0≤a)(F:LiftVector→ℝ)
    (hF:∀d,0≤F d)
    (hA:∀i j:ActualOldOrdinaryCompression432 s.L,∀d,‖actualOldOrdinaryHistoryContourFourier432 s tail ζ i j d‖≤F d)
    (B:ℝ)(hS:Summable (fun d:LiftVector=>F d*Real.exp (a*s.L*(actualOrdinaryEllCoverLength432 d+4))))
    (hB:(∑'d:LiftVector,F d*Real.exp (a*s.L*(actualOrdinaryEllCoverLength432 d+4)))≤B)
    (x:ActualOldOrdinaryPhysicalCompression432 N M)(c e:Fin 3):
    let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a
    (Summable (fun d:LiftVector=>∑j:ActualOldOrdinaryPhysicalCompression432 N M,‖A.coeff x j d c e‖*A.weight x j d) ∧
      (∑'d:LiftVector,∑j:ActualOldOrdinaryPhysicalCompression432 N M,‖A.coeff x j d c e‖*A.weight x j d)≤(4*(s.L:ℝ)^4+4)*B) ∧
    (Summable (fun d:LiftVector=>∑i:ActualOldOrdinaryPhysicalCompression432 N M,‖A.coeff i x d c e‖*A.weight i x d) ∧
      (∑'d:LiftVector,∑i:ActualOldOrdinaryPhysicalCompression432 N M,‖A.coeff i x d c e‖*A.weight i x d)≤(4*(s.L:ℝ)^4+4)*B):=by
  classical
  let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a
  let I:=ActualOldOrdinaryPhysicalCompression432 N M
  let P:=fun d:LiftVector=>F d*Real.exp (a*s.L*(actualOrdinaryEllCoverLength432 d+4))
  let C:ℝ:=4*(s.L:ℝ)^4+4
  have hP(d:LiftVector):0≤P d:=mul_nonneg (hF d) (Real.exp_pos _).le
  have hSS:=hS.mul_left C
  constructor
  · have h0(d:LiftVector):0≤∑j:I,‖A.coeff x j d c e‖*A.weight x j d:=
      Finset.sum_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg x j d))
    have hb(d:LiftVector):(∑j:I,‖A.coeff x j d c e‖*A.weight x j d)≤C*P d:=by
      calc
        _≤∑j:I,if actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL x j d then P d else 0:=
          Finset.sum_le_sum (fun j _=>actualOldOrdinaryOriginalCorrectorOnePathPrice432 N M s tail ζ U cut readF a ha F hF hA x j d c e)
        _=(((Finset.univ:Finset I).filter (fun j=>actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL x j d)).card:ℝ)*P d:=by
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        _≤_:=mul_le_mul_of_nonneg_right (by unfold C;exact_mod_cast actualOldOrdinaryOriginalContourTargetCard432 N M s.L s.hL hNM x d) (hP d)
    have ht:=Summable.of_nonneg_of_le h0 hb hSS
    refine ⟨ht,(ht.tsum_le_tsum hb hSS).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  · have h0(d:LiftVector):0≤∑i:I,‖A.coeff i x d c e‖*A.weight i x d:=
      Finset.sum_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg i x d))
    have hb(d:LiftVector):(∑i:I,‖A.coeff i x d c e‖*A.weight i x d)≤C*P d:=by
      calc
        _≤∑i:I,if actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL i x d then P d else 0:=
          Finset.sum_le_sum (fun i _=>actualOldOrdinaryOriginalCorrectorOnePathPrice432 N M s tail ζ U cut readF a ha F hF hA i x d c e)
        _=(((Finset.univ:Finset I).filter (fun i=>actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL i x d)).card:ℝ)*P d:=by
          rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        _≤_:=mul_le_mul_of_nonneg_right (by unfold C;exact_mod_cast actualOldOrdinaryOriginalContourSourceCard432 N M s.L s.hL hNM x d) (hP d)
    have ht:=Summable.of_nonneg_of_le h0 hb hSS
    refine ⟨ht,(ht.tsum_le_tsum hb hSS).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourCellCard432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourTargetCard432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourSourceCard432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorCompletePrice432
