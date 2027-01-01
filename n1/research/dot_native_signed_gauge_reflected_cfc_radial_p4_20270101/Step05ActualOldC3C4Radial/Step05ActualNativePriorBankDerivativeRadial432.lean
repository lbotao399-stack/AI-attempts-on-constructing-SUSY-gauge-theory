import Step05ActualNativePriorWeightedMonomialRadial432
import Step05ActualOriginalScalarTaylorLinear432

/-! Actual original inherited full physical C3/C4 bank source.
Given the true same unaveraged universal exp-weighted cover,
all relative lifts and face/color occurrences contribute to
the whole actual analytic physical bank and its matched Taylor
coefficients. No independent numerical previous bank is fitted. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

abbrev RawTopActualC3Label432:Type:=(Fin 3→HistTwo)×(Fin 3→Fin 3)
abbrev RawTopActualC4Label432:Type:=(Fin 4→HistTwo)×(Fin 4→Fin 3)

def rawTopActualC3PriorValue432(bank:RawTopDirectC3Bank432)(A:RawTopPhysicalPotential432 N.val)(w:ℝ):ℝ:=
  ∑x:Site N.val,rawTopWeightedMonomialValue432
    (fun p:RawTopActualC3Label432=>fun z=>rawTopActualC3Monomial432 N A x z p.1 p.2)
    (fun p z=>bank z p.1 p.2) w

def rawTopActualC4PriorValue432(bank:RawTopDirectC4Bank432)(A:RawTopPhysicalPotential432 N.val)(w:ℝ):ℝ:=
  ∑x:Site N.val,rawTopWeightedMonomialValue432
    (fun p:RawTopActualC4Label432=>fun z=>rawTopActualC4Monomial432 N A x z p.1 p.2)
    (fun p z=>bank z p.1 p.2) w

def rawTopActualC3PriorWeighted432(bank:RawTopDirectC3Bank432)(u:ℝ):Prop:=
  ∀p:RawTopActualC3Label432,Summable (fun z=>|bank z p.1 p.2| *Real.exp (u*(rawTopActualC3RouteLength432 z+4:ℕ)))

def rawTopActualC4PriorWeighted432(bank:RawTopDirectC4Bank432)(u:ℝ):Prop:=
  ∀p:RawTopActualC4Label432,Summable (fun z=>|bank z p.1 p.2| *Real.exp (u*(rawTopActualC4RouteLength432 z+6:ℕ)))

theorem rawTopActualC3PriorTaylor432(bank:RawTopDirectC3Bank432)(A:RawTopPhysicalPotential432 N.val)
    (B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC3PriorWeighted432 bank u)(k:ℕ):
    rawTopNormalizedTaylor432 (rawTopActualC3PriorValue432 N bank A) k=
      ∑x:Site N.val,∑'z:Fin 2→LiftVector,∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,
        bank z f c*rawTopDirectC3Coefficient432 N A x z f c k:=by
  let F:=fun (x:Site N.val) (p:RawTopActualC3Label432) (z:Fin 2→LiftVector)=>rawTopActualC3Monomial432 N A x z p.1 p.2
  let C:=fun (x:Site N.val) (p:RawTopActualC3Label432) (z:Fin 2→LiftVector)=>rawTopDirectC3Coefficient432 N A x z p.1 p.2
  let b:=fun (p:RawTopActualC3Label432) z=>bank z p.1 p.2
  let l:=fun z=>rawTopActualC3RouteLength432 z+4
  have hS (x:Site N.val)(p:RawTopActualC3Label432)(z:Fin 2→LiftVector):
      RawTopExpSeries432 (F x p z) (C x p z) (rawTopPriorColorCap432^3) ((2*(l z:ℝ)+4)*B):=by
    convert rawTopActualC3PriorExpSeries432 N A x z p.1 p.2 B hB hA using 1
    dsimp [l];push_cast;ring
  have han(x:Site N.val):AnalyticAt ℝ (rawTopWeightedMonomialValue432 (F x) b) 0:=
    rawTopWeightedMonomialAnalytic432 (F x) (C x) b l _ B u r
      (pow_nonneg rawTopPriorColorCapNonnegative432 _) hB hr hu hBank (hS x)
  unfold rawTopActualC3PriorValue432
  change rawTopNormalizedTaylor432 (fun w=>∑x:Site N.val,rawTopWeightedMonomialValue432 (F x) b w) k=_
  rw [rawTopNormalizedTaylorSum432 _ k (fun x=>(han x).contDiffAt)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [rawTopWeightedMonomialTaylor432 (F x) (C x) b l _ B u r
      (pow_nonneg rawTopPriorColorCapNonnegative432 _) hB hr hu hBank (hS x)]
  unfold rawTopWeightedMonomialCoefficient432
  apply tsum_congr
  intro z
  rw [Fintype.sum_prod_type]

theorem rawTopActualC4PriorTaylor432(bank:RawTopDirectC4Bank432)(A:RawTopPhysicalPotential432 N.val)
    (B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC4PriorWeighted432 bank u)(k:ℕ):
    rawTopNormalizedTaylor432 (rawTopActualC4PriorValue432 N bank A) k=
      ∑x:Site N.val,∑'z:Fin 3→LiftVector,∑f:Fin 4→HistTwo,∑c:Fin 4→Fin 3,
        bank z f c*rawTopDirectC4Coefficient432 N A x z f c k:=by
  let F:=fun (x:Site N.val) (p:RawTopActualC4Label432) (z:Fin 3→LiftVector)=>rawTopActualC4Monomial432 N A x z p.1 p.2
  let C:=fun (x:Site N.val) (p:RawTopActualC4Label432) (z:Fin 3→LiftVector)=>rawTopDirectC4Coefficient432 N A x z p.1 p.2
  let b:=fun (p:RawTopActualC4Label432) z=>bank z p.1 p.2
  let l:=fun z=>rawTopActualC4RouteLength432 z+6
  have hS (x:Site N.val)(p:RawTopActualC4Label432)(z:Fin 3→LiftVector):
      RawTopExpSeries432 (F x p z) (C x p z) (rawTopPriorColorCap432^4) ((2*(l z:ℝ)+4)*B):=by
    convert rawTopActualC4PriorExpSeries432 N A x z p.1 p.2 B hB hA using 1
    dsimp [l];push_cast;ring
  have han(x:Site N.val):AnalyticAt ℝ (rawTopWeightedMonomialValue432 (F x) b) 0:=
    rawTopWeightedMonomialAnalytic432 (F x) (C x) b l _ B u r
      (pow_nonneg rawTopPriorColorCapNonnegative432 _) hB hr hu hBank (hS x)
  unfold rawTopActualC4PriorValue432
  change rawTopNormalizedTaylor432 (fun w=>∑x:Site N.val,rawTopWeightedMonomialValue432 (F x) b w) k=_
  rw [rawTopNormalizedTaylorSum432 _ k (fun x=>(han x).contDiffAt)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [rawTopWeightedMonomialTaylor432 (F x) (C x) b l _ B u r
      (pow_nonneg rawTopPriorColorCapNonnegative432 _) hB hr hu hBank (hS x)]
  unfold rawTopWeightedMonomialCoefficient432
  apply tsum_congr
  intro z
  rw [Fintype.sum_prod_type]

theorem rawTopActualC3PriorAnalytic432(bank:RawTopDirectC3Bank432)(A:RawTopPhysicalPotential432 N.val)
    (B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC3PriorWeighted432 bank u):
    AnalyticAt ℝ (rawTopActualC3PriorValue432 N bank A) 0:=by
  let F:=fun (x:Site N.val) (p:RawTopActualC3Label432) (z:Fin 2→LiftVector)=>rawTopActualC3Monomial432 N A x z p.1 p.2
  let C:=fun (x:Site N.val) (p:RawTopActualC3Label432) (z:Fin 2→LiftVector)=>rawTopDirectC3Coefficient432 N A x z p.1 p.2
  let b:=fun (p:RawTopActualC3Label432) z=>bank z p.1 p.2
  let l:=fun z=>rawTopActualC3RouteLength432 z+4
  have hS (x:Site N.val)(p:RawTopActualC3Label432)(z:Fin 2→LiftVector):
      RawTopExpSeries432 (F x p z) (C x p z) (rawTopPriorColorCap432^3) ((2*(l z:ℝ)+4)*B):=by
    convert rawTopActualC3PriorExpSeries432 N A x z p.1 p.2 B hB hA using 1
    dsimp [l];push_cast;ring
  have han(x:Site N.val):AnalyticAt ℝ (rawTopWeightedMonomialValue432 (F x) b) 0:=
    rawTopWeightedMonomialAnalytic432 (F x) (C x) b l _ B u r
      (pow_nonneg rawTopPriorColorCapNonnegative432 _) hB hr hu hBank (hS x)
  unfold rawTopActualC3PriorValue432
  exact Finset.analyticAt_fun_sum _ (fun x _=>han x)

theorem rawTopActualC4PriorAnalytic432(bank:RawTopDirectC4Bank432)(A:RawTopPhysicalPotential432 N.val)
    (B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC4PriorWeighted432 bank u):
    AnalyticAt ℝ (rawTopActualC4PriorValue432 N bank A) 0:=by
  let F:=fun (x:Site N.val) (p:RawTopActualC4Label432) (z:Fin 3→LiftVector)=>rawTopActualC4Monomial432 N A x z p.1 p.2
  let C:=fun (x:Site N.val) (p:RawTopActualC4Label432) (z:Fin 3→LiftVector)=>rawTopDirectC4Coefficient432 N A x z p.1 p.2
  let b:=fun (p:RawTopActualC4Label432) z=>bank z p.1 p.2
  let l:=fun z=>rawTopActualC4RouteLength432 z+6
  have hS (x:Site N.val)(p:RawTopActualC4Label432)(z:Fin 3→LiftVector):
      RawTopExpSeries432 (F x p z) (C x p z) (rawTopPriorColorCap432^4) ((2*(l z:ℝ)+4)*B):=by
    convert rawTopActualC4PriorExpSeries432 N A x z p.1 p.2 B hB hA using 1
    dsimp [l];push_cast;ring
  have han(x:Site N.val):AnalyticAt ℝ (rawTopWeightedMonomialValue432 (F x) b) 0:=
    rawTopWeightedMonomialAnalytic432 (F x) (C x) b l _ B u r
      (pow_nonneg rawTopPriorColorCapNonnegative432 _) hB hr hu hBank (hS x)
  unfold rawTopActualC4PriorValue432
  exact Finset.analyticAt_fun_sum _ (fun x _=>han x)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualC3PriorTaylor432
#print axioms Step17Source.Occupied.Marked.rawTopActualC4PriorTaylor432

#print axioms Step17Source.Occupied.Marked.rawTopActualC3PriorAnalytic432
#print axioms Step17Source.Occupied.Marked.rawTopActualC4PriorAnalytic432
