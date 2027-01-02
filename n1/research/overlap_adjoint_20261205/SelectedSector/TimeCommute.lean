import SelectedSector.WordMotion

/-! A single time derivative of the original reflected first
variation suffices. Spatial charge commutation is derived next. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] {S : JointSpectrum H}
variable {D : Variations S V} (h : Directions D)

include h in
theorem Directions.pAdj (j : Fin 4) (u v : V) :
    ⟪D.read (D.p j u),D.read v⟫_ℂ = ⟪D.read u,D.read (D.p j v)⟫_ℂ := by
  have hp := actualGenerator_symmetric S j _ (actualRNMomentumRegister_generator S j)
    (D.read u) (D.read v)
  rw [h.axis,h.axis] at hp
  split_ifs at hp
  · exact hp
  simpa only [inner_neg_left,inner_neg_right,neg_inj] using hp

include h in
theorem Directions.time (u v : V) : HasDerivAt
    (fun t : ℝ => ⟪(D.read u:H),S.U (t • coordinateAxis 0) (D.read v)⟫_ℂ)
    (Complex.I * ⟪D.read u,D.read (D.p 0 v)⟫_ℂ) 0 := by
  have he := h.strong 0 v
  rw [if_pos rfl] at he
  exact weak_axis he

include h in
theorem Directions.commute_time (ht : TimeWard D) (i : Fin 2) (w : V) :
    D.read (D.p 0 (D.q i w)) = D.read (D.q i (D.p 0 w)) := by
  have hd (v : V) :
      ⟪D.read v,D.read (D.p 0 (D.q i v))⟫_ℂ = ⟪D.read v,D.read (D.q i (D.p 0 v))⟫_ℂ := by
    have he := ((h.time v (D.q i v)).sub (h.time (D.bar i v) v)).unique (ht i v)
    rw [D.reverse,sub_eq_zero] at he
    exact mul_left_cancel₀ Complex.I_ne_zero he
  exact Variations.ext (D:=D) fun u =>
    polar_diagonal D.read (D.read.comp (D.p 0 * D.q i)) D.read (D.read.comp (D.q i * D.p 0)) hd u w

omit [CompleteSpace H] in
theorem Variations.conjugate_commutes {j : Fin 4} {i : Fin 2}
    (had : ∀ u v, ⟪D.read (D.p j u),D.read v⟫_ℂ = ⟪D.read u,D.read (D.p j v)⟫_ℂ)
    (hc : ∀ w, D.read (D.p j (D.q i w)) = D.read (D.q i (D.p j w))) (v : V) :
    D.read (D.p j (D.bar i v)) = D.read (D.bar i (D.p j v)) := by
  apply Variations.ext (D:=D)
  intro u
  rw [←had,←D.adjoint,←hc,had,D.adjoint]

#print axioms XuGap.SelectedSector.Directions.pAdj
#print axioms XuGap.SelectedSector.Directions.time
#print axioms XuGap.SelectedSector.Directions.commute_time
#print axioms XuGap.SelectedSector.Variations.conjugate_commutes
end XuGap.SelectedSector
