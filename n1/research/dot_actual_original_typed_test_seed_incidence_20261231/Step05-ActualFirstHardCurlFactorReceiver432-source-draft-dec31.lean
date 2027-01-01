import ActualHardTwoParityCellSymbol432
import Mathlib.Tactic

/-! Actual fixed hard2 stationary curl factor using literal relative
tree extension. Chain identities are exact finite cubical algebra
proved mathematically in companion note; native registration kept
explicit here. No soft L-dependent inverse inferred. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators

theorem actualFirstHardE1treeCurl432 (p:HistMomentum)
    (hChain:hardFineD1 p*hardE1 p=hardEFace 2 p*histD1 p)
    (hComplex:hardFineD1 p*hardFineD0 p=0):
    hardFineD1 p*hardE1tree p=hardEFace 2 p*histD1 p:=by
  unfold hardE1tree
  rw [mul_add,←mul_assoc,hComplex,zero_mul,add_zero,hChain]

theorem actualFirstHardStationaryCurl432 (p:HistMomentum)
    (hChain:hardFineD1 p*hardE1 p=hardEFace 2 p*histD1 p)
    (hComplex:hardFineD1 p*hardFineD0 p=0):
    hardFineD1 p*actualHardA0tree p=hardLsymbol p*histD1 p:=by
  unfold actualHardA0tree hardLsymbol hardRelProj
  have hTree:=actualFirstHardE1treeCurl432 p hChain hComplex
  rw [mul_sub]
  calc
    _=hardFineD1 p*hardE1tree p-
      hardRelativeD p*(hardRelativeDstar p*hardRelativeD p)⁻¹*
        hardRelativeDstar p*(hardFineD1 p*hardE1tree p):=by
      unfold hardRelativeD
      simp only [mul_assoc]
    _=_:=by rw [hTree];simp only [sub_mul,one_mul,mul_assoc]

/-- Exact physical composed curvature source on the same actual hard
stationary extension and ordinary soft stationary column. Soft
curl algebra and quantitative bounds separate. -/
theorem actualFirstCompoundCurlReceiver432 {C:Type*}[Fintype C]
    (p:HistMomentum)(A:Matrix (Fin 4) C ℂ)
    (hChain:hardFineD1 p*hardE1 p=hardEFace 2 p*histD1 p)
    (hComplex:hardFineD1 p*hardFineD0 p=0):
    hardFineD1 p*(actualHardA0tree p*A)=
      hardLsymbol p*(histD1 p*A):=by
  rw [←mul_assoc,actualFirstHardStationaryCurl432 p hChain hComplex,mul_assoc]

/-- Actual hard constrained stationary extension retains literal
hard Q1 value. Elementary designated-edge and root-fixed tree
identities are the explicit finite native inputs. -/
theorem actualFirstHardStationaryQ1432 (p:HistMomentum)
    (hE:hardQ1*hardE1 p=1)
    (hTree:hardQ1*(hardFineD0 p*hardTreePotential p)=0)
    (hFree:hardQ1*hardFreeInclude=0):
    hardQ1*actualHardA0tree p=1:=by
  unfold actualHardA0tree
  rw [mul_sub]
  have he:hardQ1*hardE1tree p=1:=by
    unfold hardE1tree
    rw [mul_add,hE,hTree,add_zero]
  rw [he]
  simp only [←mul_assoc,hFree,zero_mul,sub_zero]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompoundCurlReceiver432
