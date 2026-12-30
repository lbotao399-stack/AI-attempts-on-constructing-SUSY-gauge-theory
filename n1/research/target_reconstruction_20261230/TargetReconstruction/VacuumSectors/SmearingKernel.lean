import TargetReconstruction.VacuumSectors.Nodes
import SchwartzKernel.Kernel

namespace TargetReconstruction.Donor
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors SchwartzKernel
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

namespace Smearing

open scoped ENNReal

/-- A common product estimate gives one kernel taking values in the bounded families of vectors. -/
theorem familyKernel {ι : Type} {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, NormedSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {k : ℕ}
    (W : ∀ i, MultilinearMap ℂ (fun _ : Fin k => Test) (H i))
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hb : ∀ i f, ‖W i f‖ ≤ C * ∏ j, sn m (f j)) :
    ∃ Φ : ∀ i, 𝓢(Fin k → E4, ℂ) →L[ℂ] H i,
      (∀ i (f : Fin k → Test) (P : 𝓢(Fin k → E4, ℂ)), (∀ x, P x = ∏ j, f j (x j)) → Φ i P = W i f) ∧
      ∃ (c : ℝ) (n : ℕ), ∀ i P, ‖Φ i P‖ ≤ c * sn n P := by
  let A : MultilinearMap ℂ (fun _ : Fin k => Test) (lp H ∞) :=
    { toFun := fun f => ⟨fun i => W i f, memℓp_infty ⟨C * ∏ j, sn m (f j), by
        rintro _ ⟨i, rfl⟩
        exact hb i f⟩⟩
      map_update_add' := fun f j x y => lp.ext (funext fun i => (W i).map_update_add f j x y)
      map_update_smul' := fun f j c x => lp.ext (funext fun i => (W i).map_update_smul f j c x) }
  have hA (f) : ‖A f‖ ≤ C * ∏ j, sn m (f j) :=
    lp.norm_le_of_forall_le (mul_nonneg hC (Finset.prod_nonneg fun _ _ => sn_nonneg _ _)) fun i => hb i f
  obtain ⟨L, hL⟩ := exists_kernel A C hC m hA
  obtain ⟨c, n, -, b⟩ := exists_sn_clm L
  refine ⟨fun i => (lp.evalCLM ℂ H ∞ i).comp L, ?_, c, n, fun i P => ?_⟩
  · intro i f P hP
    exact congrArg (lp.evalCLM ℂ H ∞ i) (hL f P hP)
  · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (L P) i).trans (b P)

end Smearing
end
end TargetReconstruction.Donor

