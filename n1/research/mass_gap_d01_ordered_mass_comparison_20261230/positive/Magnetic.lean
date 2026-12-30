import PositiveMass.Programme
import LatticeDag.Renorm

/-! The magnetic auxiliary lattice, Z, smearing functions and lower-bound question are unchanged. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {L : Selection D.R → Mixture} {Y : Xi.Auxiliary (keep D.R L)}

def origin (D : Notes tr) : Notes (massless tr) :=
  ⟨D.R,D.z,D.G,D.θ,D.a₀⟩

def magnetic (D : Notes tr) {L : Selection D.R → Mixture}
    (Y : Xi.Auxiliary (keep D.R L)) (L' : Selection (carry D) → Mixture) :
    Xi.Auxiliary (keep (carry D) L') :=
  ⟨Y.d,Y.d_pos,Y.lattice,Y.lattice_side,Y.Z,Y.Z_pos,carry D,fun _ => rfl,
    Y.f,Y.g,Y.f_nonneg,Y.g_nonneg,Y.f_int,Y.g_int,Y.sep⟩

theorem magnetic_pair (D : Notes tr) {L : Selection D.R → Mixture}
    (Y : Xi.Auxiliary (keep D.R L)) (L' : Selection (carry D) → Mixture) :
    (magnetic D Y L').pair = Y.pair ∧
    (Xi.TwistedPair (magnetic D Y L') ↔ Xi.TwistedPair Y) :=
  ⟨rfl,Iff.rfl⟩

theorem magnetic_plus (Y : Xi.Auxiliary (keep D.R L)) (L' : Selection (carry D) → Mixture)
    (V : Label) : Xi.PlusExact (magnetic D Y L') V ↔ Xi.PlusExact Y V := by
  unfold Xi.PlusExact
  rw [Y.R0_massless (fun _ _ => rfl)]
  rfl

theorem magnetic_renorm (h : OneMap.Renorm Y (origin D)) (L' : Selection (carry D) → Mixture) :
    OneMap.Renorm (magnetic D Y L') D := by
  refine ⟨OneMap.covariant_of_ren (R := D.R) (R' := carry D) rfl h.notes,h.notes,rfl,h.generators,h.reflection,
    h.scalar,h.linear,⟨h.shift.translation,h.shift.reflection,h.shift.centred⟩,?_⟩
  obtain ⟨c,hc,V,hv,he⟩ := h.plus
  exact ⟨c,hc,V,hv,(magnetic_plus (D := D) Y L' V).mpr he⟩

theorem magnetic_zero (h : passes D.mean (withMeans X)) (Y : Xi.Auxiliary (keep D.R L))
    (L' : Selection (carry D) → Mixture) : Xi.MassZero (magnetic D Y L') :=
  auxiliary h L' _ rfl

#print axioms PositiveMass.origin
#print axioms PositiveMass.magnetic
#print axioms PositiveMass.magnetic_pair
#print axioms PositiveMass.magnetic_plus
#print axioms PositiveMass.magnetic_renorm
#print axioms PositiveMass.magnetic_zero

end PositiveMass
end
