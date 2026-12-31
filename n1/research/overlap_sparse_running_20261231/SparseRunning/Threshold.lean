import SparseRunning.Waves

/-! Twenty consecutive zeros need not suffice, even for an exact six-by-six radial equation and a product readout. This is a linear system, without any assertion of lattice realization. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

def stamp (v : Fin 21 → ℂ) (p : Fin 6 × Fin 6) :=
  ∑ i, if (index i).val = p then v i else 0

theorem tabulate (v : Fin 21 → ℂ) (m : ℕ) :
    total (waves (stamp v) (radius 1 m)) = ∑ i, v i * phase i ^ m := by
  change ∑ p, waves (stamp v) (radius 1 m) p = _
  simp only [waves, stamp, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,sample_waves]

theorem first_twenty :
    ∃ x : Table 6, ∀ n : ℕ, ∀ j : Fin 21,
      total (waves x (radius 1 (65*n+j.val))) = if j.val = 20 then 1 else 0 := by
  obtain ⟨v,h⟩ := interpolate (fun j => if j.val = 20 then 1 else 0)
  refine ⟨stamp v,fun n j => ?_⟩
  rw [tabulate]
  simp only [pow_add, pow_mul, phase_period, one_pow, one_mul, h]

theorem obstruction :
    ∃ F : ℝ → Table 6,
      (∀ r : ℝ, 0 < r → HasDerivAt F ((r⁻¹ : ℝ) • ((-(left diag + right diag)) (F r))) r) ∧
      TraceTest 20 (fun n => total (F (radius 1 n))) := by
  obtain ⟨x,h⟩ := first_twenty
  have top : Tendsto (fun n : ℕ => 65*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  refine ⟨waves x, fun _ p => waves_ode _ p, ⟨fun n => 65*n, top, ?_⟩, ?_⟩
  · intro j hj
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    exact (if_neg (by omega : j ≠ 20)).symm.trans (h n ⟨j, by omega⟩).symm
  · have large : Tendsto (fun n : ℕ => 65*n + 20) atTop atTop :=
      tendsto_atTop_mono (f := fun n => 65*n) (fun n => Nat.le_add_right _ _) top
    apply lower large one_pos (k := 0)
    apply Eventually.of_forall
    intro n
    have t : total (waves x (radius 1 (65*n+20))) = 1 := (h n (20 : Fin 21)).trans (if_pos rfl)
    simp [t]

end SparseRunning

#print axioms SparseRunning.tabulate
#print axioms SparseRunning.first_twenty
#print axioms SparseRunning.obstruction
