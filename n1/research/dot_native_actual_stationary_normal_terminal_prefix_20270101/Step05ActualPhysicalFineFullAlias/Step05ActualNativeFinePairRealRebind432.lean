import Step05ActualNativeActualDirectFineModePair432
import Step05ActualNativeEllPeriodization432
import Step05ActualNativeActualNormalFromDirectPair432

/-! Exact same signed original physical F and E rows, not a
replacement by the analytic J symbol. Periodization and real casts
identify the complete direct physical bilinear pairing. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance finePairRealN : NeZero N.val:=⟨N.ne_zero⟩
local instance finePairRealM : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeSignedJRealRead432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3)(t:Fin 2)
    (hAbs:∀q:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z e.2.1 q|)):
    let B:=rawTopOrdinarySignedPotential432 N cut center h A
    rawTopNativeSignedJPhysicalRow432 steps row cut center h (fun e c=>(A e c:ℂ)) e t=
      if t=0 then ((Real.sqrt row.cdfine*rawTopOrdinaryPhysicalFineTaylorF432 N B e 1):ℂ)
      else (rawTopOrdinaryPhysicalFineTaylorE432 N steps row B e 1:ℂ):=by
  intro B
  unfold rawTopNativeSignedJPhysicalRow432
  simp_rw [←rawTopNativeSignedComplexPotentialRealRead432]
  exact rawTopNativeComplexJRealFineRead432 steps row B e t hAbs

theorem rawTopNativeActualFinePairRealRebind432
    (step:ActualOrdinaryHistoryStep)(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut:RawTopOrdinaryCoordinate432 N)(w v:RawTopOriginalJointTangent432 N M→ℝ)
    (hcd:0≤row.cdfine)
    (hAbs:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|)):
    let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    (rawTopNativeActualFinePair432 (step:=step) steps row cut w v:ℂ)=
    rawTopNativeFinePairComplex432 steps row cut center
      (fun e c=>(rawTopOriginalJointFine432 N M w e c:ℂ))
      (fun e c=>(rawTopOriginalJointFine432 N M v e c:ℂ)):=by
  intro center
  unfold rawTopNativeFinePairComplex432 rawTopNativeActualFinePair432
  push_cast
  simp_rw [rawTopNativeSignedJRealRead432 steps row cut center _ _ _ _ (hAbs _)]
  simp only [Fintype.sum_prod_type (α₁:=Site N.val) (α₂:=HistTwo×Fin 3),
    Fintype.sum_prod_type (α₁:=HistTwo) (α₂:=Fin 3),Fintype.sum_prod_type (α₁:=Fin 3) (α₂:=HistTwo×Fin 2),
    Fintype.sum_prod_type (α₁:=HistTwo) (α₂:=Fin 2),Fin.sum_univ_two,Fin.isValue,if_true,one_ne_zero,if_false,
    Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul]
  try simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Fin 3))) (t:=(Finset.univ:Finset HistTwo))]
  try simp_rw [show ∀x y:ℝ,(Real.sqrt row.cdfine*x)*(Real.sqrt row.cdfine*y)=row.cdfine*x*y from fun x y=>by
    calc _=(Real.sqrt row.cdfine)^2*x*y:=by ring
         _=_:=by rw [Real.sq_sqrt hcd]]
  push_cast
  have hxy(x y:ℂ):((Real.sqrt row.cdfine:ℂ)*x)*((Real.sqrt row.cdfine:ℂ)*y)=(row.cdfine:ℂ)*x*y:=by
    calc _=(Real.sqrt row.cdfine:ℂ)^2*x*y:=by ring
         _=_:=by rw [show (Real.sqrt row.cdfine:ℂ)^2=(row.cdfine:ℂ) from by exact_mod_cast Real.sq_sqrt hcd]
  try simp_rw [hxy]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro c _
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFinePairRealRebind432
