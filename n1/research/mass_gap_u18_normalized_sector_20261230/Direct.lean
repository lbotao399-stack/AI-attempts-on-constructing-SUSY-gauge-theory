import PhysicalSector.SectorInput
import PhysicalSector.CompactData
import PhysicalSector.Threshold

/-! Direct gap on the measured chart. In particular this does not use
a gap or a decay theorem about a different component. -/
noncomputable section
open GoT GoT.Physical GoT.Ward XuGap.NativeSchwartz
namespace PhysicalSector

variable {T : Theory} {M : Model T} {ξ w : ℂ}

structure Direct (M : Model T) : Prop where
  data : CanonicalData M.C (fzStress M.F (2 * M.c)) (2 * M.c) M.s
  compact : ∀ h : SYM T, (compact_chart M h).allTests ∧
    CanonicalData (compact_chart M h) (fzStress M.F (2 * M.c)) (2 * M.c) M.s
  expansion : ∀ h : SYM T,
    Expansion (compact_chart M h) (fzStress M.F (2 * M.c)) (2 * M.c) M.s M.one
  measurements : Measurements M.Z (stressLabel M.C (2 * M.c))
  witness : ∃ e, Joint M e ∧ T.U.SpectrumIn (gapped e) ∧ EnergyFloor T e

theorem direct (h : SYM T) (a : Matched M ξ w) : Direct M := by
  obtain ⟨gi, gl, gs⟩ := WardProof.GroupFacts
  obtain ⟨k, rows⟩ := sector_input h a
  have kc := compact_data h k
  obtain ⟨e, he, z, q, hp, cut, rg, supp⟩ := rows.spectrum
  have sp := spectrum_of_word M he ((M.Z.word_iff_mass he).mpr fun p h' =>
    (supp p h').imp_right And.right)
  have flat : M.J.cut e = M.J.cut 0 := by
    ext v
    rw [cut, M.J.vacuum_projection _ M.Z.fields.normalized M.Z.ground M.Z.unique]
  exact ⟨k, fun h => ⟨compact_all M h, kc⟩, fun _ => rows, k.measure, e, ⟨he, z, q, hp, cut, rg, supp⟩, sp, floor_of_flat h M.toBase he.le flat⟩

theorem Direct.mass (a : Direct M) : MassGap T := by
  obtain ⟨e, he, sp, floor⟩ := a.witness
  exact ⟨e, he.1, sp, floor⟩

#print axioms PhysicalSector.Direct
#print axioms PhysicalSector.direct
#print axioms PhysicalSector.Direct.mass
end PhysicalSector
