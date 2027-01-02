import Step05ActualNativeFinePairRealRebind432
import Step05ActualNativeJointP2Unified432

/-! Exact direct real P2 equals half the same complex physical
self pairing, for arbitrary actual cut and center and same signed
F/E physical rows. No toy auxiliary coarse field. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable (N:ℕ+)
local instance directP2N:NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopNativeDirectFineP2ComplexSelf432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(A:RawTopPhysicalPotential432 N.val)
    (hcd:0≤row.cdfine)(hAbs:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|)):
    (2:ℂ)*(rawTopOrdinaryFineP2_432 N steps row cut center A:ℂ)=
      rawTopNativeFinePairComplex432 steps row cut center (fun e c=>(A e c:ℂ)) (fun e c=>(A e c:ℂ)):=by
  unfold rawTopOrdinaryFineP2_432 rawTopOrdinaryFineP2Channel432 rawTopNativeFinePairComplex432
  push_cast
  simp_rw [rawTopNativeSignedJRealRead432 steps row cut center _ _ _ _ (hAbs _)]
  simp only [Fintype.sum_prod_type (α₁:=Site N.val) (α₂:=HistTwo×Fin 3),
    Fintype.sum_prod_type (α₁:=HistTwo) (α₂:=Fin 3),Fintype.sum_prod_type (α₁:=Fin 3) (α₂:=HistTwo×Fin 2),
    Fintype.sum_prod_type (α₁:=HistTwo) (α₂:=Fin 2),Fin.sum_univ_two,Fin.isValue,if_true,one_ne_zero,if_false,
    Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul]
  try simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Fin 3))) (t:=(Finset.univ:Finset HistTwo))]
  have hxy(x y:ℂ):((Real.sqrt row.cdfine:ℂ)*x)*((Real.sqrt row.cdfine:ℂ)*y)=(row.cdfine:ℂ)*x*y:=by
    calc _=(Real.sqrt row.cdfine:ℂ)^2*x*y:=by ring
         _=_:=by rw [show (Real.sqrt row.cdfine:ℂ)^2=(row.cdfine:ℂ) from by exact_mod_cast Real.sq_sqrt hcd]
  push_cast
  try simp_rw [hxy]
  have hC:(Fintype.card RawTopOrdinarySignedChannel432:ℂ)≠0:=by
    exact_mod_cast (show Fintype.card RawTopOrdinarySignedChannel432≠0 from Fintype.card_ne_zero)
  field_simp [hC]
  rw [←Finset.sum_div]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectFineP2ComplexSelf432
