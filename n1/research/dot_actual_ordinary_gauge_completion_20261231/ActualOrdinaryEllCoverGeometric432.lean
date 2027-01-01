import ActualOrdinaryEllPhysicalFiniteLinearity432
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Exact exponential-cover summability receiver for the actual
cumulative ell Fourier coefficient array. Remaining analytic
producer is the physical contour bound on actualEllSymbol;
no unrelated positive row or generic matrix price. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

def actualIntSignNatEquiv432:Bool×ℕ ≃ ℤ where
  toFun p:=if p.1 then Int.negSucc p.2 else Int.ofNat p.2
  invFun z:=match z with
    | Int.ofNat k=>(false,k)
    | Int.negSucc k=>(true,k)
  left_inv p:=by rcases p with ⟨b,k⟩; cases b <;> rfl
  right_inv z:=by cases z <;> rfl

theorem actualIntGeomSummable432 (r:ℝ)(hr:0≤r)(h1:r<1):
    Summable (fun z:ℤ=>r^z.natAbs):=by
  let e:=actualIntSignNatEquiv432
  have hNat:Summable (fun n:ℕ=>‖r^n‖):=by
    simpa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr _)] using
      (summable_geometric_of_lt_one hr h1)
  have hBool:Summable (fun _ : Bool=>‖(1:ℝ)‖):=summable_finite _
  have hprod:Summable (fun p:Bool×ℕ=>r^p.2):=by
    simpa using (summable_mul_of_summable_norm hBool hNat)
  have he:Summable (fun p:Bool×ℕ=>r^(e p).natAbs):=
    hprod.of_nonneg_of_le (fun p=>pow_nonneg hr _) (fun p=>by
      rcases p with ⟨b,k⟩
      cases b
      · exact le_rfl
      · change r^(k+1)≤r^k
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hr k) h1.le)
  exact e.summable_iff.mp he

/-- Literal four signed integer lifted coordinates, not modular
representatives. This is only an enumeration of the cover. -/
def actualLiftTupleEquiv432:(ℤ×ℤ)×(ℤ×ℤ) ≃ LiftVector where
  toFun p:=fun i=>if i=0 then p.1.1 else if i=1 then p.1.2
    else if i=2 then p.2.1 else p.2.2
  invFun z:=((z 0,z 1),(z 2,z 3))
  left_inv p:=by simp
  right_inv z:=by funext i; fin_cases i <;> simp

theorem actualLiftGeomSummable432 (r:ℝ)(hr:0≤r)(h1:r<1):
    Summable (fun z:LiftVector=>r^(∑i:Fin 4,(z i).natAbs)):=by
  have hZ:Summable (fun z:ℤ=>‖r^z.natAbs‖):=by
    simpa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr _)] using
      actualIntGeomSummable432 r hr h1
  have h2:=summable_mul_of_summable_norm hZ hZ
  have h2N:Summable (fun z:ℤ×ℤ=>‖r^z.1.natAbs*r^z.2.natAbs‖):=by
    simpa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))] using h2
  have h4:=summable_mul_of_summable_norm h2N h2N
  have he:Summable (fun p:(ℤ×ℤ)×(ℤ×ℤ)=>
      r^(∑i:Fin 4,(actualLiftTupleEquiv432 p i).natAbs)):=by
    simpa [actualLiftTupleEquiv432,Fin.sum_univ_four,pow_add,mul_assoc] using h4
  exact actualLiftTupleEquiv432.summable_iff.mp he

/-- Exact genuine coefficient envelope supplied by physical strip
contour for actual modified H and its actual positive sqrt. -/
def ActualOrdinaryEllContourCoefficientBound432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants):Prop:=
  ∃C r:ℝ,0≤C ∧ 0≤r ∧ r<1 ∧
    ∀(z:LiftVector)(p q:HistTwo),
      |actualOrdinaryStationaryEllCoeff gaugeHs row z p q|≤
        C*r^(∑i:Fin 4,(z i).natAbs)

theorem actualOrdinaryEllCoverAbsSummableFromContour432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualOrdinaryEllContourCoefficientBound432 gaugeHs row):
    ActualOrdinaryEllCoverAbsSummable432 gaugeHs row:=by
  obtain ⟨C,r,hC,hr,h1,hb⟩:=h
  intro p q
  exact ((actualLiftGeomSummable432 r hr h1).mul_left C).of_nonneg_of_le
    (fun z=>abs_nonneg _) (fun z=>hb z p q)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllCoverAbsSummableFromContour432
