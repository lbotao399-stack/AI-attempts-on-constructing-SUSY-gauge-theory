import SzDense
import SzBound

/-!
# Pass from the local core to all smooth kets and Hilbert bras
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

variable {A D : Module.End ℂ T.U.smooth} {Z : T.H →L[ℂ] T.H}

theorem extend_ket (s : Seed T) (d : IsAdj A D) (w : T.U.smooth)
    (h : ∀ v ∈ T.localVectors,
      Tendsto (fun i => ⟪(w : T.H),(atPoint T (X i) A v : T.H)⟫_ℂ) F
        (𝓝 ⟪(w : T.H),Z (v : T.H)⟫_ℂ)) (v : T.U.smooth) :
    Tendsto (fun i => ⟪(w : T.H),(atPoint T (X i) A v : T.H)⟫_ℂ) F
      (𝓝 ⟪(w : T.H),Z (v : T.H)⟫_ℂ) := by
  obtain ⟨C,_,k⟩ := orbit_bound (T := T) D A d.symm w
  have t (u : T.H) : Tendsto (fun i => ⟪u,(atPoint T (X i) D w : T.H)⟫_ℂ) F
      (𝓝 ⟪u,Z.adjoint (w : T.H)⟫_ℂ) := by
    refine extend_test s (C := C) (f := fun i => (atPoint T (X i) D w : T.H))
      (fun i => k (X i)) ?_ u
    intro z p
    have r (i : ι) := at_adj d.symm (X i) w z
    simp_rw [r,ContinuousLinearMap.adjoint_inner_right]
    simpa using (h z p).star
  have r (i : ι) := at_adj d (X i) v w
  simp_rw [r,← ContinuousLinearMap.adjoint_inner_left]
  simpa using (t v).star

theorem extend_both (s : Seed T) (d : IsAdj A D)
    (h : ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors,
      Tendsto (fun i => ⟪(w : T.H),(atPoint T (X i) A v : T.H)⟫_ℂ) F
        (𝓝 ⟪(w : T.H),Z (v : T.H)⟫_ℂ)) (v : T.U.smooth) (w : T.H) :
    Tendsto (fun i => ⟪w,(atPoint T (X i) A v : T.H)⟫_ℂ) F (𝓝 ⟪w,Z (v : T.H)⟫_ℂ) := by
  obtain ⟨C,_,k⟩ := orbit_bound (T := T) A D d v
  refine extend_test s (C := C) (fun i => k (X i)) ?_ w
  exact fun z p => extend_ket s d z (fun y q => h y q z p) v

#print axioms SectorLimit.extend_ket
#print axioms SectorLimit.extend_both
end SectorLimit
