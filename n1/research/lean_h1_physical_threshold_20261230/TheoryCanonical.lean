import TheoryStrict
import TheorySpectrum
import TheoryWeak

/-!
# A mass determined by T alone, without choosing a spectral model
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

def threshold (T : Theory) : ℝ := sInf (energies T)

theorem threshold_eq (h : SYM T) (M : Model T) : threshold T = edge M :=
  (open_floor h M).1.csInf_eq (by
    obtain ⟨v,hv,u,_⟩ := trial h M (lt_add_one (edge M))
    exact ⟨_,v,hv,u,rfl⟩)

theorem calibrated (h : SYM T) :
    0 < threshold T ∧ IsGLB (energies T) (threshold T) ∧ threshold T ∉ energies T ∧
    IsGreatest {d : ℝ | EnergyFloor T d} (threshold T) ∧
    IsGreatest {d : ℝ | 0 < d ∧ T.U.SpectrumIn (gapped d)} (threshold T) ∧
    (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ threshold T)) ∧
    ∀ v : ℕ → T.U.smooth, Minimizes (T := T) (threshold T) v → ∀ x : T.H,
      Tendsto (fun n => ⟪x, (v n : T.H)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨M⟩ := model_exists h
  rw [threshold_eq h M]
  exact ⟨edge_pos h M, (open_floor h M).1, (open_floor h M).2, best_floor h M, best_spectrum h M,
    fun d hd => (spectrum_iff_floor h M hd).trans (floor_le h M d), fun _ => weak_zero h M⟩

#print axioms GoT.Physical.threshold
#print axioms GoT.Physical.threshold_eq
#print axioms GoT.Physical.calibrated
end GoT.Physical
