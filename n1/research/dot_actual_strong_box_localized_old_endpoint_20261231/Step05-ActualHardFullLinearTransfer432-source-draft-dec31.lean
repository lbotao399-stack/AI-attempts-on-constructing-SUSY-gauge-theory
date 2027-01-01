import Step05ActualHardAdjustedDefectAndTransfer432

/-! Full hard transfer on every physical raw one-form. Actual
J_f and J_h contour metric, actual L′ and true hard Q1. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHardMPhysicalLinearTransfer432
    (c:ActualHardRowConstants)(p:HistMomentum)
    (hK:(actualHardFineHinv c p).IsHermitian)
    (hH:((actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹).IsHermitian)
    (hJ:actualHardFineHinv c p*((actualHardFineJ c p)ᴴ*actualHardFineJ c p)=1)
    (hJd:(actualHardJ c (-p))ᵀ=(actualHardJ c p)ᴴ)
    (hLd:(actualHardLprime (-p))ᵀ=(actualHardLprime p)ᴴ)
    (hIH:(actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹*
      actualRegularHsymbol actualHardTwoPoleSplit p=1)
    (hL:(actualHardLprime (-p))ᵀ*hardFineD1 p=
      actualRegularHsymbol actualHardTwoPoleSplit p*histD1 p*hardQ1):
    (actualHardM c p)ᴴ*actualHardFineJ c p*hardFineD1 p=
      actualHardJ c p*histD1 p*hardQ1:=by
  let J:=actualHardJ c p
  let Jf:=actualHardFineJ c p
  let K:=actualHardFineHinv c p
  let Hi:=(actualRegularHsymbol actualHardTwoPoleSplit p)⁻¹
  let Lp:=actualHardLprime p
  unfold actualHardM actualHardT
  rw [hJd]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hH,hK]
  change (J*Hi*Lpᴴ*K*Jfᴴ)*Jf*hardFineD1 p=_
  calc
    _=J*Hi*Lpᴴ*(K*(Jfᴴ*Jf))*hardFineD1 p:=by noncomm_ring
    _=J*Hi*(Lpᴴ*hardFineD1 p):=by rw [hJ,Matrix.mul_one];noncomm_ring
    _=J*(Hi*actualRegularHsymbol actualHardTwoPoleSplit p)*histD1 p*hardQ1:=by
      rw [←hLd,hL];noncomm_ring
    _=_:=by rw [hIH,Matrix.mul_one]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardMPhysicalLinearTransfer432
