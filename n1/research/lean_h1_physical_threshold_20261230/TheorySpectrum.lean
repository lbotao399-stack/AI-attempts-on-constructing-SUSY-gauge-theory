import TheoryRecover
import TheoryOptimal

/-!
# Same-rate equivalences for the original physical spectrum

The spectral inclusion alone implies the Hamiltonian inequality.
The reverse direction uses the Lorentz action at the threshold.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem spectrum_iff_floor (h : SYM T) (M : Model T) {d : ℝ} (hd : 0 < d) :
    T.U.SpectrumIn (gapped d) ↔ EnergyFloor T d := by
  obtain ⟨gi, gl, gs⟩ := WardProof.GroupFacts
  rw [floor_iff_word h M hd]
  exact ⟨fun sp => (M.Z.word_iff_mass hd).mpr (support_of_spectrum M.toBase sp),
    spectrum_of_word M hd⟩

theorem best_spectrum (h : SYM T) (M : Model T) :
    IsGreatest {d : ℝ | 0 < d ∧ T.U.SpectrumIn (gapped d)} (edge M) := by
  have p := edge_pos h M
  refine ⟨⟨p, (spectrum_iff_floor h M p).mpr (best_floor h M).1⟩, ?_⟩
  rintro d ⟨hd, spec⟩
  exact (best_floor h M).2 ((spectrum_iff_floor h M hd).mp spec)

theorem spectrum_iff_probe (h : SYM T) (M : Model T) {v : T.H}
    (hv : v ∈ M.J.bottomProbes) {d : ℝ} (hd : 0 < d) :
    T.U.SpectrumIn (gapped d) ↔ M.J.denseRead {v} d :=
  (spectrum_iff_floor h M hd).trans ((floor_iff_word h M hd).trans (M.Z.one_probe_iff hv hd))

#print axioms GoT.Physical.spectrum_iff_floor
#print axioms GoT.Physical.best_spectrum
#print axioms GoT.Physical.spectrum_iff_probe
end GoT.Physical
