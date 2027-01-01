import ChargeLimit.ModeSeam
import ChargeLimit.ModeSymbol

/-! The exact finite-volume symbol on all spin and color amplitudes, at every seam. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

abbrev Amplitude := Fin 3 → Fin 4 → ℂ

def plane (cut : Lattice N) (z : Phase) (v : Amplitude) (p : Component N) : ℂ :=
  wave cut z p.1 * v p.2.2 p.2.1

theorem Anti.joint (h : Anti N z) (cut : Lattice N) (v : Amplitude) :
    Joint cut z (plane cut z v) := by
  intro i
  funext ⟨x,s,a⟩
  rw [hop_trivial,Pi.smul_apply,smul_eq_mul]
  simp only [plane,← mul_assoc,h.step]

lemma plane_ne (cut : Lattice N) (z : Phase) {v : Amplitude} (hv : v ≠ 0) :
    plane cut z v ≠ 0 := by
  intro he
  apply hv
  funext a s
  simpa [plane,wave_origin] using congrFun he (cut+1,s,a)

lemma on_spin (B : Spin) (u : Component N → ℂ) (x : Lattice N) (s : Fin 4) (a : Fin 3) :
    (onSpin B *ᵥ u) (x,s,a) = ∑ b, B s b * u (x,b,a) := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,onSpin,Matrix.one_apply]

lemma plane_spin (cut : Lattice N) (z : Phase) (v : Amplitude) (B : Spin) :
    onSpin B *ᵥ plane cut z v = plane cut z (fun a => B *ᵥ v a) := by
  funext ⟨x,s,a⟩
  rw [on_spin]
  simp only [plane,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Anti.plane_action (h : Anti N z) (cut : Lattice N) (v : Amplitude) :
    (2:ℝ) • (overlap cut (trivialField N) *ᵥ plane cut z v) =
      plane cut z (fun a => symbol z *ᵥ v a) := by
  rw [(h.joint cut v).action,plane_spin]

end ChargeLimit.Dispersion
