import TargetReconstruction.Reconstruction.Nodes
import TargetReconstruction.Reconstruction.Coordinates
import GoT.Lib.Move

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Translation is isometric, so the two strongly continuous actions compose continuously. -/
private theorem joint_continuous (U : PoincareRep H) (ψ : H) :
    Continuous fun p : Space × TargetReconstruction.SL2 => U.trans (toOld p.1) (U.lor p.2 ψ) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_dist_tendsto_zero.mpr ?_
  have h₁ := tendsto_iff_dist_tendsto_zero.mp (((U.lor_continuous ψ).comp continuous_snd).tendsto p)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp
    (((U.trans_continuous (U.lor p.2 ψ)).comp (toOld.continuous.comp continuous_fst)).tendsto p)
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) (by simpa using h₁.add h₂)
  refine (dist_triangle _ (U.trans (toOld q.1) (U.lor p.2 ψ)) _).trans
    (add_le_add (le_of_eq ?_) le_rfl)
  exact (U.trans (toOld q.1)).dist_map _ _

/-- The time and space orbits are differentiable on the smooth domain. -/
private theorem orbit_diff (U : PoincareRep H) {ψ : H} (h : ψ ∈ U.smooth) (x : Space) :
    DifferentiableAt ℝ (fun t : ℝ => U.trans (toOld (t • x)) ψ) 0 := by
  have c : ContDiff ℝ ∞ fun a => U.trans a ψ := h
  exact (c.differentiable (by simp)).differentiableAt.comp 0
    (toOld.toContinuousLinearEquiv.differentiableAt.comp 0
      (((hasDerivAt_id (0 : ℝ)).smul_const x).differentiableAt))

/-- The representation and vacuum satisfy the Poincaré clauses in the new coordinates. -/
theorem poincareCoordinates : PoincareCoordinates := by
  intro V _ _ o H _ _ _ U Ω φ W h
  refine ⟨h.fields.vacuum_norm, Ω.property, ?_, ?_, joint_continuous U, ?_, ?_, ?_⟩
  · ext ψ
    simp [new]
    exact GoT.Move.trans_zero U ψ
  · intro a b A B
    ext ψ
    change U.trans (toOld _) (U.lor (A * B) ψ) =
      U.trans (toOld a) (U.lor A (U.trans (toOld b) (U.lor B ψ)))
    rw [map_add, toOld_lorentz, U.trans_add, U.covariant, map_mul]
    rfl
  · intro a A ψ hψ
    exact PoincareRep.trans_mem (PoincareRep.lor_mem (U := U) hψ A) (toOld a)
  · intro μ ψ hψ
    simp only [new, map_one]
    exact orbit_diff U hψ _
  · intro a A
    change U.trans (toOld a) (U.lor A Ω) = Ω
    rw [h.vacuum_lor]
    exact h.fields.vacuum_trans _

end
end TargetReconstruction.Donor

