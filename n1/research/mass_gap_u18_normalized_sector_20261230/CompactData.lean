import PhysicalSector.CompactCircles

/-! Transfer the unweakened stress identity and normalization, the
tensor action, the adjoint and the circles to the compact real chart. -/
noncomputable section
open GoT GoT.Ward XuGap
namespace PhysicalSector

variable {T : Theory} {M : Model T} (h : SYM T) {U : SpinStress (Lab T)}
    {κ : ℝ} {s : Lab T}

def compact_lorentz (h : SYM T) {B : SpinKinematics M.Z.action} (R : PointLorentz M.C B) :
    PointLorentz (compact_chart M h) B :=
  ⟨R.act, R.field, R.axial, R.left, R.right, R.charge⟩

def compact_parity (h : SYM T) {B : SpinKinematics M.Z.action} {R : PointLorentz M.C B}
    (P : PointParity R) : PointParity (compact_lorentz h R) :=
  ⟨P.sign, fun f => P.test f.1, P.label, P.rotate⟩

theorem compact_normalization (r : StressNormalization M.C U) :
    StressNormalization (compact_chart M h) U :=
  ⟨fun x y f => r.even x y f.1, r.div, r.charge⟩

theorem compact_data (k : CanonicalData M.C U κ s) :
    CanonicalData (compact_chart M h) U κ s := by
  obtain ⟨B, R, P, B₀, law, ward⟩ := k.spin
  obtain ⟨L, adj, stress⟩ := k.dagger
  exact ⟨⟨B, compact_lorentz h R, compact_parity h P, B₀, ⟨law.grade, law.turn⟩, ward⟩,
    compact_real M h k.real, compact_labels M h,
    ⟨L, ⟨fun f => adj.adj f.1, adj.derivative⟩, stress⟩, k.coefficient, k.identity,
    compact_normalization h k.norm, k.nonzero, compact_circles h k.circles⟩

#print axioms PhysicalSector.compact_lorentz
#print axioms PhysicalSector.compact_parity
#print axioms PhysicalSector.compact_normalization
#print axioms PhysicalSector.compact_data
end PhysicalSector
