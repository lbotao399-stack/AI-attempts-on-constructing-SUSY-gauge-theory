import XuGap.SpinStretch
import XuGap.SpinLift

/-!
# The weight expansion for every lift of the boost

Group equal weights after taking the finite support of the input field.
Several copies and several slots can have the same weight.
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable (D : TensorLaw P B₀)

include D in
theorem TensorLaw.stretch (t : ℝ) (k : B₀.L.copy) (x : B₀.space k) :
    R.pull t (B₀.inject k x) = B₀.inject k (slotStretch _ _ t x) := by
  suffices (R.pull t).comp (B₀.inject k) = (B₀.inject k).comp (slotStretch _ _ t)
    from LinearMap.congr_fun this x
  apply spinPair_ext
  intro u d
  simp only [LinearMap.comp_apply,PointLorentz.pull,D.turn,B.inverse_forward,
    longSpin_dotted (by rw [map_inv₀,Complex.conj_ofReal] :
      conj ((Real.exp (t/2):ℂ)⁻¹) = (Real.exp (t/2):ℂ)⁻¹),slotStretch_power]

include D in
theorem TensorLaw.basis_weight (t : ℝ) (g : Λ) (e : B.matrix g = longSpin (Real.exp (t/2)))
    (i : B₀.L.indices) : R.act g⁻¹ (B₀.basis i) =
      (Real.exp (t*pairWeight i.2):ℂ) • B₀.basis i := by
  have h := D.factors (e.trans (B.forward_symbol t).symm)
  have q : R.act g⁻¹ = R.pull t := by
    apply LinearMap.ext
    intro v
    apply R.injective g
    rw [R.undo,h,PointLorentz.pull,R.undo]
  obtain ⟨k,j⟩ := i
  rw [q,← B₀.inject_unit,D.stretch,slotStretch_basis,map_smul]

include D in
theorem TensorLaw.weights : R.Weights := by
  intro v
  let f : B₀.L.indices → ℝ := fun i => pairWeight i.2
  let s := (B₀.basis.repr v).support
  let x (i : B₀.L.indices) := (B₀.basis.repr v) i • B₀.basis i
  refine ⟨s.image f,fun k => ∑ i ∈ s.filter (fun i => f i = k), x i,?_,?_⟩
  · rw [Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem f)]
    exact (B₀.decompose v).symm
  intro k _ t g e
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have a : pairWeight i.2 = k := (Finset.mem_filter.mp hi).2
  unfold x
  rw [map_smul,D.basis_weight t g e,a,smul_comm]

#print axioms XuGap.TensorLaw.stretch
#print axioms XuGap.TensorLaw.basis_weight
#print axioms XuGap.TensorLaw.weights

end XuGap
