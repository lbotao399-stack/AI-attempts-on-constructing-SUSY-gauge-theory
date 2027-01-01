import TargetVacuumContinuation.Polar

/-! Continuity of the periodic overlap on the original closed regular set. No particular Wilson gap constant is needed. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N : ℕ+}

theorem hop_cont (i : Fin 4) : Continuous (fun U : GaugeField N => periodicHopping U i) := by
  refine continuous_matrix fun p q => ?_
  simp only [periodicHopping, Matrix.of_apply]
  split_ifs
  · exact continuous_const.mul
      ((adjoint_continuous.comp (continuous_apply (p.1,i))).matrix_elem _ _)
  · exact continuous_const

theorem herm_cont : Continuous (herm (N := N)) := by
  unfold herm periodicWilson
  refine continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun i _ => ?_))
  have h := hop_cont (N := N) i
  exact (continuous_const.sub ((h.add h.star).const_smul (1/2:ℝ))).add
    (continuous_const.mul ((h.sub h.star).const_smul (1/2:ℝ)))

theorem sign_cont :
    ContinuousOn (fun U : GaugeField N => cfc Real.sign (herm U)) {U | Regular U} := by
  apply ContinuousOn.cfc_of_mem_nhdsSet Real.sign _ herm_cont.continuousOn
    (fun U h => periodic_self U h) sign_away
  rw [isClosed_singleton.isOpen_compl.mem_nhdsSet]
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨U,hu,hx⟩ := hx
  intro e
  exact zero_away U hu ((show x = 0 from e) ▸ hx)

theorem overlap_cont :
    ContinuousOn (periodicOverlap (N := N)) {U | Regular U} :=
  (continuousOn_const.add (continuousOn_const.mul sign_cont)).const_smul (1/2:ℝ)

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.hop_cont
#print axioms TargetVacuumContinuation.herm_cont
#print axioms TargetVacuumContinuation.sign_cont
#print axioms TargetVacuumContinuation.overlap_cont
