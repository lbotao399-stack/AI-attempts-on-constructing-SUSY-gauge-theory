import XuGap.FiniteSpinOrbit

/-!
# Point fields split into weights for every transverse frame
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

variable (p : A.tensorFields)

include p in
theorem SpinMultiplet.longitudinal_mul (t r : ℝ) :
    A.act (B.longitudinal t)⁻¹ * A.act (B.longitudinal r)⁻¹ =
      A.act (B.longitudinal (t+r))⁻¹ := by
  rw [← map_mul]
  apply A.factors p
  apply LinearMap.ext
  intro v
  have c (i : Fin 2) :
      (B.matrix ((B.longitudinal t)⁻¹ * (B.longitudinal r)⁻¹)) (spinUnit i) =
      B.matrix (B.longitudinal (t+r))⁻¹ (spinUnit i) := by
    rw [map_mul,Module.End.mul_apply,B.inverse_column,map_smul,B.inverse_column,B.inverse_column,
      smul_smul,add_mul,Real.exp_add,Complex.ofReal_mul,mul_comm]
  rw [← spinUnit_expansion v,map_add,map_add,map_smul,map_smul,map_smul,map_smul,c,c]

include p in
theorem SpinMultiplet.longitudinal_terms (v : V) :
    ∃ (s : Finset ℝ) (b : ℝ → V), ∀ t,
      A.act (B.longitudinal t)⁻¹ v = ∑ k ∈ s, (Real.exp (t*k) : ℂ) • b k := by
  obtain ⟨n,w,a,h⟩ := p v
  let f : Fin n → ℝ := fun i => wordWeight (w i)
  let y : Fin n → V := fun i => spinMonomial 1 (w i) • a i
  refine ⟨Finset.univ.image f,fun k => ∑ i ∈ Finset.univ.filter (fun i => f i = k), y i,?_⟩
  intro t
  rw [h,← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem f)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : wordWeight (w i) = k := (Finset.mem_filter.mp hi).2
  rw [B.inverse_monomial,e,mul_smul]

include p in
theorem SpinMultiplet.longitudinal_weights (v : V) :
    ∃ (s : Finset ℝ) (b : ℝ → V), v = ∑ k ∈ s, b k ∧
      ∀ k ∈ s, ∀ t, A.act (B.longitudinal t)⁻¹ (b k) = (Real.exp (t*k) : ℂ) • b k := by
  obtain ⟨s,b,h⟩ := A.longitudinal_terms p v
  refine ⟨s,b,orbit_weights (fun t => A.act (B.longitudinal t)⁻¹) ?_ ?_ v s b h⟩
  · simp [B.longitudinal_zero]
  intro t r w
  rw [← Module.End.mul_apply,A.longitudinal_mul p]

theorem SpinMultiplet.act_cancel (g : Λ) (v : V) : A.act g⁻¹ (A.act g v) = v := by
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

include p in
theorem SpinMultiplet.lab_weights (v : V) :
    ∃ (s : Finset ℝ) (b : ℝ → V), v = ∑ k ∈ s, b k ∧
      ∀ k ∈ s, ∀ t, A.act (B.labBoost hu t) (b k) = (Real.exp (t*k) : ℂ) • b k := by
  obtain ⟨s,b,h,d⟩ := A.longitudinal_weights p (A.act (B.rotateTo hu) v)
  refine ⟨s,fun k => A.act (B.rotateTo hu)⁻¹ (b k),?_,?_⟩
  · rw [← map_sum,← h,A.act_cancel]
  intro k hk t
  rw [SpinKinematics.labBoost,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
    ← Module.End.mul_apply (A.act (B.rotateTo hu)) (A.act (B.rotateTo hu)⁻¹),
    ← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,d k hk,map_smul]

#print axioms XuGap.SpinMultiplet.longitudinal_mul
#print axioms XuGap.SpinMultiplet.longitudinal_terms
#print axioms XuGap.SpinMultiplet.longitudinal_weights
#print axioms XuGap.SpinMultiplet.act_cancel
#print axioms XuGap.SpinMultiplet.lab_weights

end XuGap
