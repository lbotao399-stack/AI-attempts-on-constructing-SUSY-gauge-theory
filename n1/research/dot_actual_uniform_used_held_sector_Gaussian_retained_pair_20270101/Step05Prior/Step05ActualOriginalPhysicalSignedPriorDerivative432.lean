import Step05ActualOriginalPhysicalPriorBankDerivative432
import Step05ActualOriginalPhysicalSignedFineScalarDerivative432

/-! Complete actual original inherited labelled C3/C4 bank
Taylor coefficients, with full true signed ordinary average.
The only remaining inherited input is the complete original
uniform absolute bank price at its actual path length. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopActualSignedPriorValue432(f:RawTopPhysicalPotential432 N.val→ℝ→ℝ)
    (cut center:RawTopOrdinaryCoordinate432 N)(A:RawTopPhysicalPotential432 N.val)(w:ℝ):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,f (rawTopOrdinarySignedPotential432 N cut center h A) w)/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

theorem rawTopActualSignedPriorTaylor432(f:RawTopPhysicalPotential432 N.val→ℝ→ℝ)
    (cut center:RawTopOrdinaryCoordinate432 N)(A:RawTopPhysicalPotential432 N.val)
    (hf:∀h:RawTopOrdinarySignedChannel432,AnalyticAt ℝ (f (rawTopOrdinarySignedPotential432 N cut center h A)) 0)(k:ℕ):
    rawTopNormalizedTaylor432 (rawTopActualSignedPriorValue432 N f cut center A) k=
      (∑h:RawTopOrdinarySignedChannel432,rawTopNormalizedTaylor432
        (f (rawTopOrdinarySignedPotential432 N cut center h A)) k)/(Fintype.card RawTopOrdinarySignedChannel432:ℝ):=by
  let F:=fun h:RawTopOrdinarySignedChannel432=>f (rawTopOrdinarySignedPotential432 N cut center h A)
  have hs:AnalyticAt ℝ (fun t=>∑h:RawTopOrdinarySignedChannel432,F h t) 0:=
    Finset.analyticAt_fun_sum _ (fun h _=>hf h)
  unfold rawTopActualSignedPriorValue432
  change rawTopNormalizedTaylor432 (fun t=>(∑h,F h t)/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)) k=_
  simp only [div_eq_inv_mul]
  rw [rawTopNormalizedTaylorScalar432 _ _ k hs.contDiffAt,rawTopNormalizedTaylorSum432 F k
    (fun h=>(hf h).contDiffAt)]

theorem rawTopActualSignedC3PriorLeading432(bank:RawTopDirectC3Bank432)(A:RawTopPhysicalPotential432 N.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC3PriorWeighted432 bank u):
    rawTopNormalizedTaylor432 (rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N bank) cut center A) 3=
      rawTopDirectC3Leading432 N cut center bank A:=by
  let A':=fun h:RawTopOrdinarySignedChannel432=>rawTopOrdinarySignedPotential432 N cut center h A
  have hA'(h:RawTopOrdinarySignedChannel432):∀l,‖rawTopPhysicalStoredMatrix432 (A' h) l‖≤B:=
    rawTopOriginalSignedStoredBound432 N A B hA cut center h
  rw [rawTopActualSignedPriorTaylor432 _ _ _ _ _ (fun h=>rawTopActualC3PriorAnalytic432 N bank (A' h)
    B u r hB hr hu (hA' h) hBank)]
  unfold rawTopDirectC3Leading432
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  rw [rawTopActualC3PriorTaylor432 N bank (A' h) B u r hB hr hu (hA' h) hBank]
  simp_rw [rawTopDirectC3CoeffThree432]
  rfl

theorem rawTopActualSignedC3PriorQuartic432(bank:RawTopDirectC3Bank432)(A:RawTopPhysicalPotential432 N.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC3PriorWeighted432 bank u):
    rawTopNormalizedTaylor432 (rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N bank) cut center A) 4=
      rawTopDirectC3Quartic432 N cut center bank A:=by
  let A':=fun h:RawTopOrdinarySignedChannel432=>rawTopOrdinarySignedPotential432 N cut center h A
  have hA'(h:RawTopOrdinarySignedChannel432):∀l,‖rawTopPhysicalStoredMatrix432 (A' h) l‖≤B:=
    rawTopOriginalSignedStoredBound432 N A B hA cut center h
  rw [rawTopActualSignedPriorTaylor432 _ _ _ _ _ (fun h=>rawTopActualC3PriorAnalytic432 N bank (A' h)
    B u r hB hr hu (hA' h) hBank)]
  unfold rawTopDirectC3Quartic432
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  rw [rawTopActualC3PriorTaylor432 N bank (A' h) B u r hB hr hu (hA' h) hBank]
  simp_rw [rawTopDirectC3CoeffFour432]
  rfl

theorem rawTopActualSignedC4PriorLeading432(bank:RawTopDirectC4Bank432)(A:RawTopPhysicalPotential432 N.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC4PriorWeighted432 bank u):
    rawTopNormalizedTaylor432 (rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N bank) cut center A) 4=
      rawTopDirectC4Leading432 N cut center bank A:=by
  let A':=fun h:RawTopOrdinarySignedChannel432=>rawTopOrdinarySignedPotential432 N cut center h A
  have hA'(h:RawTopOrdinarySignedChannel432):∀l,‖rawTopPhysicalStoredMatrix432 (A' h) l‖≤B:=
    rawTopOriginalSignedStoredBound432 N A B hA cut center h
  rw [rawTopActualSignedPriorTaylor432 _ _ _ _ _ (fun h=>rawTopActualC4PriorAnalytic432 N bank (A' h)
    B u r hB hr hu (hA' h) hBank)]
  unfold rawTopDirectC4Leading432
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  rw [rawTopActualC4PriorTaylor432 N bank (A' h) B u r hB hr hu (hA' h) hBank]
  simp_rw [rawTopDirectC4CoeffFour432]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualSignedPriorTaylor432
#print axioms Step17Source.Occupied.Marked.rawTopActualSignedC3PriorLeading432
#print axioms Step17Source.Occupied.Marked.rawTopActualSignedC3PriorQuartic432
#print axioms Step17Source.Occupied.Marked.rawTopActualSignedC4PriorLeading432
