import ActualOldHistoryContourCorrectorEndpointGeometry432
import ActualOldHistoryPhysicalAPColorPrice432

/-! Literal actual contour corrector countable positive
weighted row and column from one true scalar Fourier price.
Complete compression cell index count ≤4L^4+4, physical
AP/color exact. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (hNM:N.val=s.L*M.val)
local notation "I"=>SpinCompression N M
variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)(r:(Paper.Lattice N×Fin 4)→List Read)
variable (a:ℝ)(ha:0≤a)(ζ:ℂ)(F:LiftVector→ℝ)
variable (hF:∀d,0≤F d)
variable (hA:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellResolvent432 hs s ζ) d i j‖≤F d)
local notation "A"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ U cut r a

theorem actualOldHistoryCompressionCellCard432:
    Fintype.card (ActualCellCompression s.L)≤4*s.L^4+4:=by
  unfold ActualCellCompression
  rw [Fintype.card_sum]
  have hp:Fintype.card (ActualCellFinePlus s.L)≤Fintype.card (ActualCellSpin s.L):=Fintype.card_subtype_le _
  have hm:Fintype.card ActualCellCoarseMinus≤Fintype.card (Fin 4):=Fintype.card_subtype_le _
  simp [ActualCellSpin,HistAlias,Fintype.card_fun,Fintype.card_prod,mul_comm] at hp
  simpa [add_comm] using Nat.add_le_add hp hm

theorem actualOldHistoryCorrectorTargetCard432(i:I)(d:LiftVector):
    ((Finset.univ:Finset I).filter (fun j=>actualOldCompressionEndpointOK432 s.L s.positive i j d)).card
      ≤4*s.L^4+4:=by
  classical
  let S:=((Finset.univ:Finset I).filter (fun j=>actualOldCompressionEndpointOK432 s.L s.positive i j d))
  have hi:Set.InjOn (actualSpinCompressionCellIndex s.L s.positive) ↑S:=by
    intro x hx y hy hxy
    exact actualOldCompressionTargetCellInjective432 s.L s.positive hNM i d
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
    (by simpa using actualOldHistoryCompressionCellCard432 s)

theorem actualOldHistoryCorrectorSourceCard432(j:I)(d:LiftVector):
    ((Finset.univ:Finset I).filter (fun i=>actualOldCompressionEndpointOK432 s.L s.positive i j d)).card
      ≤4*s.L^4+4:=by
  classical
  let S:=((Finset.univ:Finset I).filter (fun i=>actualOldCompressionEndpointOK432 s.L s.positive i j d))
  have hi:Set.InjOn (actualSpinCompressionCellIndex s.L s.positive) ↑S:=by
    intro x hx y hy hxy
    exact actualOldCompressionSourceCellInjective432 s.L s.positive hNM j d
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  exact (Finset.card_le_card_of_injOn _ (fun _ _=>Finset.mem_univ _) hi).trans
    (by simpa using actualOldHistoryCompressionCellCard432 s)

def actualOldContourCorrectorScalarPrice432(d:LiftVector):ℝ:=
  F d*Real.exp (a*s.L*((∑q:Fin 4,(d q).natAbs:ℕ)+4))

theorem actualOldHistoryCorrectorOnePathPrice432(i j:I)(d:LiftVector)(c e:Fin 3):
    ‖(A).coeff i j d c e‖*(A).weight i j d≤
      if actualOldCompressionEndpointOK432 s.L s.positive i j d
      then actualOldContourCorrectorScalarPrice432 s a F d else 0:=by
  unfold actualOldCompressionEndpointOK432 actualOldContourCorrectorScalarPrice432
  by_cases h:actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite s.L i)
    (canonicalRoute (actualSpinCompressionLift s.L s.positive i j d))=actualSpinCompressionFineSite s.L j
  · simp only [actualOldHistoryCellCorrectorBank432,h,if_true,Matrix.smul_apply,smul_eq_mul,norm_mul]
    rw [actualOldHistoryPaperAPNorm432,mul_one]
    apply mul_le_mul
    · exact (mul_le_of_le_one_right (norm_nonneg _)
        (actualOldHistoryPaperTransportEntryNorm432 U (actualSpinCompressionFineSite s.L i) _ c e)).trans (hA _ _ _)
    · apply Real.exp_le_exp.mpr
      have hh:=actualOldCompressionCanonicalLength432 s.L s.positive i j d
      apply mul_le_mul_of_nonneg_left _ ha
      exact_mod_cast (show (canonicalRoute (actualSpinCompressionLift s.L s.positive i j d)).length
        ≤s.L*((∑q:Fin 4,(d q).natAbs)+4) by
          rw [Nat.mul_add]; exact hh.trans_eq (by ring))
    · positivity
    · exact hF d
  · simp [actualOldHistoryCellCorrectorBank432,h]

variable (B:ℝ)(hS:Summable(actualOldContourCorrectorScalarPrice432 s a F))
variable (hB:(∑'d,actualOldContourCorrectorScalarPrice432 s a F d)≤B)
local notation "P"=>actualOldContourCorrectorScalarPrice432 s a F

theorem actualOldHistoryCorrectorCompleteRowPrice432(i:I)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑j:I,‖(A).coeff i j d c e‖*(A).weight i j d)∧
      (∑'d:LiftVector,∑j:I,‖(A).coeff i j d c e‖*(A).weight i j d)≤(4*(s.L:ℝ)^4+4)*B:=by
  classical
  have h0:∀d:LiftVector,0≤∑j:I,‖(A).coeff i j d c e‖*(A).weight i j d:=
    fun d=>Finset.sum_nonneg(fun j _=>mul_nonneg (norm_nonneg _) ((A).weight_nonneg i j d))
  have hb:∀d:LiftVector,(∑j:I,‖(A).coeff i j d c e‖*(A).weight i j d)≤(4*(s.L:ℝ)^4+4)*P d:=by
    intro d
    calc
      _≤∑j:I,if actualOldCompressionEndpointOK432 s.L s.positive i j d then P d else 0:=
        Finset.sum_le_sum(fun j _=>actualOldHistoryCorrectorOnePathPrice432 hs s U cut r a ha ζ F hF hA i j d c e)
      _=(((Finset.univ:Finset I).filter (fun j=>actualOldCompressionEndpointOK432 s.L s.positive i j d)).card:ℝ)*P d:=by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldHistoryCorrectorTargetCard432 s hNM i d)
        (mul_nonneg (hF d) (Real.exp_pos _).le)
  have hSS:=hS.mul_left (4*(s.L:ℝ)^4+4)
  have ht:=Summable.of_nonneg_of_le h0 hb hSS
  refine ⟨ht,(ht.tsum_le_tsum hb hSS).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

theorem actualOldHistoryCorrectorCompleteColumnPrice432(j:I)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑i:I,‖(A).coeff i j d c e‖*(A).weight i j d)∧
      (∑'d:LiftVector,∑i:I,‖(A).coeff i j d c e‖*(A).weight i j d)≤(4*(s.L:ℝ)^4+4)*B:=by
  classical
  have h0:∀d:LiftVector,0≤∑i:I,‖(A).coeff i j d c e‖*(A).weight i j d:=
    fun d=>Finset.sum_nonneg(fun i _=>mul_nonneg (norm_nonneg _) ((A).weight_nonneg i j d))
  have hb:∀d:LiftVector,(∑i:I,‖(A).coeff i j d c e‖*(A).weight i j d)≤(4*(s.L:ℝ)^4+4)*P d:=by
    intro d
    calc
      _≤∑i:I,if actualOldCompressionEndpointOK432 s.L s.positive i j d then P d else 0:=
        Finset.sum_le_sum(fun i _=>actualOldHistoryCorrectorOnePathPrice432 hs s U cut r a ha ζ F hF hA i j d c e)
      _=(((Finset.univ:Finset I).filter (fun i=>actualOldCompressionEndpointOK432 s.L s.positive i j d)).card:ℝ)*P d:=by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldHistoryCorrectorSourceCard432 s hNM j d)
        (mul_nonneg (hF d) (Real.exp_pos _).le)
  have hSS:=hS.mul_left (4*(s.L:ℝ)^4+4)
  have ht:=Summable.of_nonneg_of_le h0 hb hSS
  refine ⟨ht,(ht.tsum_le_tsum hb hSS).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

end
end Step17Source.Occupied.Marked
