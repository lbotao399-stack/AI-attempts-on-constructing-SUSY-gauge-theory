import B7ActualOldVacuumScalarShiftFinite432
import SlopeSelection.Magnetic
import VacuumShare.Half

/-! Original same physical identity paired line and extra reset prefix
supply the original ScalarShift; existing magnetic-point proof supplies
LateFloor before any use of vacuum energy sign. Target import un-replayed. -/
noncomputable section
open Filter Topology Set MeasureTheory
open LatticeGap LatticeDag LatticeDag.Energy Recon
open SlopeSelection

namespace B7ActualOldVacuumShift
variable {fam:CouplingFamily}{S:Disk fam}{j l K:ℕ}{C:ℝ}

theorem actual_original_scalarShift
    (R0 R1 B:ℝ)
    (source:∀ i N,∀ δ∈Icc (fam.lo+C) fam.hi,∀ y∈Icc (δ-C) δ,
      (fam.tr δ).β (i+l*K) N=(fam.tr y).β i (N+K) →
      ∃ r s:ℝ,∃ v:ℕ→ℝ,
        v 0=S.w y i (N+K) ∧
        Real.exp (S.w δ (i+l*K) N+r)=Real.exp (v K+s) ∧
        |r|≤R0*S.L (i+l*K)^4 ∧ |s|≤R1*S.L (i+l*K)^4 ∧
        ∀ q<K,|v (q+1)-v q|≤B*S.L (i+l*K)^4):
    ScalarShift S l K C:=by
  refine ⟨R0+R1+(K:ℝ)*B,?_⟩
  intro i N δ hδ y hy hb
  obtain ⟨r,s,v,hv,hEq,hr,hs,hReset⟩:=source i N δ hδ y hy hb
  have hpos:0≤S.L (i+l*K)^4:=by positivity
  have h:=scalar_shift_same_actual_identity K (S.w δ (i+l*K) N) r s v
    (S.L (i+l*K)^4) (S.L (i+l*K)^4) R0 R1 B hpos hpos hEq hr hs hReset rfl
  rwa [hv] at h

theorem actual_original_lateFloor (lat:Lattices fam j l)
    (hK:0<K)(hc:0<C)(width:fam.lo+4*C≤fam.hi)
    (size:PartitionSize S)(small:SmallBoxes S (l*K))
    (shift:CouplingShift fam l K C)(scalar:ScalarShift S l K C):
    VacuumShare.LateFloor S (l*K):=by
  obtain ⟨A,hA⟩:=SlopeSelection.magnetic_point lat hK hc width size small shift scalar
  exact ⟨A,Eventually.of_forall fun i=>Eventually.of_forall fun N=>hA (i*(l*K)) N⟩

end B7ActualOldVacuumShift
