import ActualManyForwardIntactOwnProfile432
import Mathlib.Tactic

/-! Exact actual first hard2 typed-seed budget after hNum/hMag packet
payment: existing hard-forward marked cost spends one half of the
remaining exponent; comparison-only Delta may spend another quarter,
not reuse the first half. Its own original zero-seed symbol is zero.
The measured comparison price is supplied by actual fixed-stage
ordered-region source, not by a new independent seed probability. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Paper XuGap.ActualChosenSeedSector851
open scoped BigOperators
variable (N:ℕ+){JMark B Flag:Type*}[Fintype JMark][DecidableEq JMark]
  [DecidableEq B][DecidableEq Flag]
variable (mark:JMark→ActualMixedStrengthMark N)
variable (Sf:Finset (Paper.Lattice (N*2)×Fin 4×Fin 4))
variable (Sn:Finset B)(Bad:Finset Flag)

theorem actualMarkedOwnComparisonDeltaJointReserve432
    (tMark a u C:ℝ)(ht:0<tMark)(ht1:tMark≤1)(ha:0≤a)(hC:0≤C)(hu:0≤u)
    (hDelay:Real.log tMark⁻¹≤a/2)
    (hRoots:Function.Injective (fun j:JMark=>(mark j).x))
    (hCmp:u*C≤Real.exp ((a/4)*((actualChosenSeeds Sf Sn Bad).card:ℝ))):
    Real.exp (-a*((actualChosenSeeds Sf Sn Bad).card:ℝ))*
      (tMark⁻¹)^(actualMarkedOwnSeedCount N mark Sf)*(u*C)≤
      Real.exp (-(a/4)*((actualChosenSeeds Sf Sn Bad).card:ℝ)):=by
  have hOwn:=actualMarkedOwnSeedReserve N mark Sf Sn Bad tMark a 1 ht ht1 ha
    (by simpa using hDelay) hRoots
  have hOwn':Real.exp (-a*((actualChosenSeeds Sf Sn Bad).card:ℝ))*
      (tMark⁻¹)^(actualMarkedOwnSeedCount N mark Sf)≤
      Real.exp (-(a/2)*((actualChosenSeeds Sf Sn Bad).card:ℝ)):=by
    simpa using hOwn
  calc
    _≤Real.exp (-(a/2)*((actualChosenSeeds Sf Sn Bad).card:ℝ))*(u*C):=
      mul_le_mul_of_nonneg_right hOwn' (mul_nonneg hu hC)
    _≤Real.exp (-(a/2)*((actualChosenSeeds Sf Sn Bad).card:ℝ))*
        Real.exp ((a/4)*((actualChosenSeeds Sf Sn Bad).card:ℝ)):=
      mul_le_mul_of_nonneg_left hCmp (Real.exp_nonneg _)
    _=_:=by rw [←Real.exp_add];congr 1;ring

/-- Only for the comparison-only marked difference: no selected
seed means no original changed-region factors. The caller provides
the exact empty-region coefficient receipt, not a claim that
the entire marked physical difference is zero. -/
theorem actualMarkedOwnComparisonDeltaZeroSeed432
    (a tMark u C:ℝ)
    (hEmpty:(actualChosenSeeds Sf Sn Bad).card=0→C=0)
    (hs:(actualChosenSeeds Sf Sn Bad).card=0):
    Real.exp (-a*((actualChosenSeeds Sf Sn Bad).card:ℝ))*
      (tMark⁻¹)^(actualMarkedOwnSeedCount N mark Sf)*(u*C)=0:=by
  rw [hEmpty hs,mul_zero,mul_zero]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualMarkedOwnComparisonDeltaJointReserve432
