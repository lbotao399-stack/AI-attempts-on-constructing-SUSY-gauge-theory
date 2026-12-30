import PhysicalSector.CanonicalH1
import PhysicalSector.Normalized
import PhysicalSector.PointDagger
import PhysicalSector.Native
import PhysicalSector.CompactSpacelike

/-! Realize the common physical tensor inputs on the model attached
to the selected component, using the same label and coefficient. -/
noncomputable section
open MeasureTheory Filter Topology GoT GoT.Ward XuGap.NativeSchwartz
namespace PhysicalSector

variable {T : Theory} {M : Model T} {ξ w : ℂ}

set_option maxHeartbeats 900000 in
theorem sector_input (h : SYM T) (a : Matched M ξ w) :
    CanonicalData M.C (fzStress M.F (2 * M.c)) (2 * M.c) M.s ∧
    Expansion (compact_chart M h) (fzStress M.F (2 * M.c)) (2 * M.c) M.s M.one := by
  obtain ⟨g₁, g₂, g₃⟩ := WardProof.GroupFacts
  obtain ⟨t5, t6, t7, t8, t9, t10⟩ := circles_input
  obtain ⟨⟨Fr, _⟩, real, _⟩ := t5 T h M
  obtain ⟨Hk, B₀, law, act⟩ := t6 T h M Fr
  obtain ⟨Y⟩ := t7 T h M Fr
  obtain ⟨u⟩ := t8 T h M Fr Hk
  obtain ⟨rad, grad⟩ := t9 T h M Fr Y
  obtain ⟨d₁, d₂, Δ, K, sheet⟩ := t10 T h M Fr law.weights Hk u
  have sp : XuGap.SpacelikeInputs u.X law.weights Δ K := fun x₀ h₀ =>
    ⟨grad x₀ h₀, fun v hv e => sheet x₀ h₀ v hv e⟩
  have circ := GlueLemma.circles_of_spacelike (law.content act) (law.current act) law.weights
    u.X rad sp
  obtain ⟨L, adj⟩ := field_dagger M h
  have ward : XuGap.TensorWard M.F B₀ := by
    intro y hy
    rw [← act]
    exact Hk.W.ward y hy
  have nz := mul_ne_zero two_ne_zero M.c_ne
  have norm := normalized h a (labels_parity Fr.P.label)
  have cl : XuGap.TensorLaw (compact_parity h Fr.P) B₀ := ⟨law.grade, law.turn⟩
  have ca : XuGap.FieldDagger (compact_fields M h) L :=
    ⟨fun f => adj.adj f.1, adj.derivative⟩
  refine ⟨⟨⟨Fr.B, Fr.R, Fr.P, B₀, law, ward⟩, real, exhausts M, ⟨L, adj, fz_dagger adj _⟩,
    nz, fz_identity M.F nz, norm, a.nonzero, circ⟩, ?_⟩
  exact Expansion.mk cl act (compact_real M h real) (compact_all M h)
    (compact_labels M h) ca (fz_dagger adj _) nz (fz_identity M.F nz)
    (compact_normalization h norm) (compact_product h u.X)
    (compact_radial h rad) (compact_spacelike h sp)

#print axioms PhysicalSector.sector_input
end PhysicalSector
