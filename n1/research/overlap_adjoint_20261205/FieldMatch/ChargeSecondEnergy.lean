import ChargeClosedSpin
import FluxHamiltonian

/-!
# The second energy identity controls every ordered product
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

theorem charge_energy_trace (q : Charges g e) (x : D) :
    (∑ i, ((⟪q.physical.Q i x,s.energy (q.physical.Q i x)⟫_ℂ).re +
      (⟪q.physical.bar i x,s.energy (q.physical.bar i x)⟫_ℂ).re)) = 4 * ‖s.energy x‖^2 := by
  have a (i) :
      ⟪q.physical.Q i x,s.energy (q.physical.Q i x)⟫_ℂ +
        ⟪q.physical.bar i x,s.energy (q.physical.bar i x)⟫_ℂ =
      ⟪x,(q.physical.Q i * q.physical.bar i + q.physical.bar i * q.physical.Q i)
        (s.energy x)⟫_ℂ := by
    rw [← q.time,← Module.End.mul_apply,← Module.End.mul_apply (q.physical.P 0),
      (q.physical.commQ 0 i).eq,(q.physical.commBar 0 i).eq,Module.End.mul_apply,
      Module.End.mul_apply,q.physical.adj,q.physical.adj_bar,add_comm,LinearMap.add_apply,
      inner_add_right]
    rfl
  rw [Fin.sum_univ_two,← Complex.add_re,a,← Complex.add_re,a,← Complex.add_re,
    ← inner_add_right,← LinearMap.add_apply,← Fin.sum_univ_two (fun i =>
      q.physical.Q i * q.physical.bar i + q.physical.bar i * q.physical.Q i),
    q.physical.trace,q.time,LinearMap.smul_apply,inner_smul_right,← s.symmetry,
    Complex.mul_re,show (⟪s.energy x,s.energy x⟫_ℂ).re = ‖s.energy x‖^2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) _]
  simp

theorem charge_energy_bound (q : Charges g e) (i : Fin 2) (x : D) :
    (⟪(q.Q i).act x,s.energy ((q.Q i).act x)⟫_ℂ).re ≤ 4 * ‖s.energy x‖^2 ∧
    (⟪(q.Q i).dagger.act x,s.energy ((q.Q i).dagger.act x)⟫_ℂ).re ≤ 4 * ‖s.energy x‖^2 := by
  have h := Finset.single_le_sum (f := fun j =>
      (⟪q.physical.Q j x,s.energy (q.physical.Q j x)⟫_ℂ).re +
      (⟪q.physical.bar j x,s.energy (q.physical.bar j x)⟫_ℂ).re)
      (fun _ _ => add_nonneg (q.positive _) (q.positive _)) (Finset.mem_univ i)
  rw [charge_energy_trace] at h
  exact ⟨(le_add_of_nonneg_right (q.positive _)).trans h,
    (le_add_of_nonneg_left (q.positive _)).trans h⟩

theorem energy_reduces (s : Sector D) : reducesEnergy s s.Hamiltonian :=
  fun E h v => s.cut.reduce E h v

theorem energy_cut_graph (s : Sector D) (x y : H) :
    (x,y) ∈ s.G.graph ↔
    ∀ n : ℕ, (s.energy (s.cut.core (Nat.cast_nonneg n) x) : H) = s.P n y := by
  rw [← hamiltonian_graph s]
  exact cut_graph (energy_reduces s) x y

theorem energy_domain (s : Sector D) (x : H) :
    x ∈ s.G.domain ↔ ∃ C : ℝ, ∀ n : ℕ,
      ‖s.energy (s.cut.core (Nat.cast_nonneg n) x)‖^2 ≤ C := by
  rw [← hamiltonian_graph s]
  exact cut_squares (energy_reduces s) x

#print axioms XuGap.EnergyUnits.charge_energy_trace
#print axioms XuGap.EnergyUnits.charge_energy_bound
#print axioms XuGap.EnergyUnits.energy_reduces
#print axioms XuGap.EnergyUnits.energy_cut_graph
#print axioms XuGap.EnergyUnits.energy_domain

end EnergyUnits
end XuGap
