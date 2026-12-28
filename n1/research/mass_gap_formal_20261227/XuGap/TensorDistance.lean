import XuGap.PhysicalQuadratic
import XuGap.ConeBand

/-!
# A first derivative bound for the physical compressed tensor

The true translations need only be strongly continuous on the full
Hilbert space. The derivative in norm is taken on a finite band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


theorem axis_read (j k : Fin 4) : axis j k = if j = k then 1 else 0 := by
  cases j using Fin.cases with
  | zero =>
    cases k using Fin.cases with
    | zero => rfl
    | succ k => simp [axis,coordinateAxis,jointVector,eq_comm]
  | succ j =>
    cases k using Fin.cases with
    | zero => simp [axis,coordinateAxis,jointVector]
    | succ k =>
      change EuclideanSpace.single j (1:ℝ) k = _
      simp [EuclideanSpace.single_apply,eq_comm]

theorem sum_axes (x : Momentum) : ∑ k, x k • axis k = x := by
  ext j
  change (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ) (∑ k, x k • axis k) = _
  rw [map_sum]
  change ∑ k, x k * axis k j = x j
  simp [axis_read]

theorem axis_symbol (j : HookIdx) (E : ℝ) : DirectionSymbol E ((1:ℝ) • axis j)
    (momentumSymbol j E) := by
  refine ⟨momentum_bounded _ _,?_⟩
  intro p hp
  rw [one_smul,real_inner_comm,axis,jointVector_pair]
  change momentumSymbol j E p = ↑(component j p) * energySymbol E p
  by_cases h : p.1 ≤ E <;> simp [momentumSymbol,energySymbol,hp,h]

variable (i : TripleIndex → ι) (p : TripleIndex) {e : ℝ}

theorem ContinuumSector.tensor_supported (e : ℝ) :
    compressed (S.cut e) (X.tensorFamily i p e) = X.tensorFamily i p e :=
  physicalPoint_nested _ le_rfl _

theorem ContinuumSector.tensor_motion_origin (j : HookIdx) (e : ℝ) :
    HasDerivAt (fun t : ℝ => S.transport (t • axis j) (X.tensorFamily i p e))
      (X.tensorGrad i (j,p) e) 0 := by
  have h := (axis_symbol j e).derivative (X.tensorFamily i p e) S 0
  rw [HasLineDerivAt] at h
  simp only [JointSpectrum.moving,zero_add,one_smul,S.transport_zero,
    X.tensor_supported] at h
  exact h

theorem ContinuumSector.tensor_motion_axis (j : HookIdx) (e t : ℝ) :
    HasDerivAt (fun a : ℝ => S.transport (a • axis j) (X.tensorFamily i p e))
      (S.transport (t • axis j) (X.tensorGrad i (j,p) e)) t := by
  have h := ((S.transport (t • axis j)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (X.tensor_motion_origin i p j e)
  have h' := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h :
    HasDerivAt (fun a : ℝ => S.transport (t • axis j)
      (S.transport (a • axis j) (X.tensorFamily i p e)))
      (S.transport (t • axis j) (X.tensorGrad i (j,p) e)) (t-t))
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  change S.transport (a • axis j) _ = S.transport _ (S.transport ((a-t) • axis j) _)
  rw [← S.transport_add,← add_smul,show t+(a-t) = a by ring]

theorem ContinuumSector.tensor_step (j : HookIdx) (e t : ℝ) :
    ‖S.transport (t • axis j) (X.tensorFamily i p e) - X.tensorFamily i p e‖ ≤
      magnitude (X.tensorGrad i) e * ‖t‖ := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => S.transport (s • axis j) (X.tensorFamily i p e))
    (f' := fun s : ℝ => S.transport (s • axis j) (X.tensorGrad i (j,p) e))
    (fun s _ => (X.tensor_motion_axis i p j e s).hasDerivWithinAt)
    (fun s _ => (S.transport_bound _ _).trans (le_magnitude _ e (j,p)))
    (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [zero_smul,S.transport_zero,sub_zero] using h

omit [CompleteSpace H] in
theorem JointSpectrum.distance_add (J : JointSpectrum H) (A : H →L[ℂ] H) (x y : Momentum) :
    ‖J.transport (x+y) A - A‖ ≤ ‖J.transport x A - A‖ + ‖J.transport y A - A‖ := by
  rw [add_comm x,J.transport_add]
  have h := norm_sub_le_norm_sub_add_norm_sub (J.transport y (J.transport x A)) (J.transport y A) A
  rw [← map_sub] at h
  exact h.trans (add_le_add (J.transport_bound y _) le_rfl)

theorem ContinuumSector.tensor_distance (e : ℝ) (x : Momentum) :
    ‖X.tensorFamily i p e - S.transport x (X.tensorFamily i p e)‖ ≤
      4 * magnitude (X.tensorGrad i) e * ‖x‖ := by
  let A := X.tensorFamily i p e
  let G := magnitude (X.tensorGrad i) e
  have h (s : Finset (Fin 4)) : ‖S.transport (∑ j ∈ s, x j • axis j) A - A‖ ≤
      ∑ _j ∈ s, G * ‖x‖ := by
    induction s using Finset.induction_on with
    | empty => simp [S.transport_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (S.distance_add _ _ _).trans (add_le_add ((X.tensor_step i p a e (x a)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (magnitude_nonneg _ _))) ih)
  have g := h Finset.univ
  rw [sum_axes] at g
  rw [norm_sub_rev]
  exact g.trans_eq (by simp [G,mul_assoc])

#print axioms XuGap.axis_read
#print axioms XuGap.sum_axes
#print axioms XuGap.axis_symbol
#print axioms XuGap.ContinuumSector.tensor_supported
#print axioms XuGap.ContinuumSector.tensor_motion_origin
#print axioms XuGap.ContinuumSector.tensor_motion_axis
#print axioms XuGap.ContinuumSector.tensor_step
#print axioms XuGap.JointSpectrum.distance_add
#print axioms XuGap.ContinuumSector.tensor_distance

end XuGap
