import XuGap.WindowAction
import XuGap.WindowChoice
import XuGap.TensorSlope

/-! Differentiate the real tensor law in a bilinear reading.
It suffices to choose a finite tensor window for its first argument.
The second argument and the output are unrestricted. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}

theorem expand_left {m : ℕ} (A : TensorWindow B₀ m)
    (f : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) {x : V} (hx : A.covers x) (y : V) :
    f x y = ∑ i, A.read x i * f (B₀.basis (A.labels i)) y := by
  have h := congrArg ((f.flip y).comp A.restore) ((Pi.basisFun ℂ (Fin m)).sum_repr (A.read x))
  unfold TensorWindow.covers at hx
  simpa only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,LinearMap.comp_apply,
    LinearMap.flip_apply,A.restore_unit,hx] using h.symm

variable (D : TensorLaw P B₀) {L : SpinPath} (G : TensorRate L)

include D in
theorem pair_rate (f : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    LeftSlope (fun z => f (R.act (B.track L z) x) (R.act (B.track L z) y))
      (f (B₀.axis G x) y + f x (B₀.axis G y)) := by
  obtain ⟨m,A,h⟩ := B₀.cover {x}
  have hx : A.covers x := h x (Finset.mem_singleton_self _)
  have e : B₀.central A.mask x = x := (A.restore_read x).symm.trans hx
  have hz (z : ℂ) : A.covers (R.act (B.track L z) x) := by
    rw [TensorWindow.covers,A.restore_read,D.central_turn,e]
  have hv : A.covers (B₀.axis G x) := by
    rw [TensorWindow.covers,A.restore_read,B₀.central_axis,e]
  simp_rw [expand_left A f (hz _),expand_left A f hv,expand_left A f hx,←Finset.sum_add_distrib]
  apply LeftSlope.sum
  intro i
  have u := (D.rate G x ((LinearMap.proj i).comp A.read)).mul
    (D.rate G y (f (B₀.basis (A.labels i))))
  simpa only [LinearMap.comp_apply,LinearMap.proj_apply,D.track_start] using u

include D in
theorem intertwiner_derivative (f : V →ₗ[ℂ] V →ₗ[ℂ] V)
    (cov : ∀ g v w, R.act g (f v w) = f (R.act g v) (R.act g w)) (v w : V) :
    B₀.axis G (f v w) = f (B₀.axis G v) w + f v (B₀.axis G w) := by
  apply output_ext
  intro l
  rw [map_add]
  have e := D.rate G (f v w) l
  simp only [cov] at e
  exact e.unique (pair_rate D G ((LinearMap.llcomp ℂ V V ℂ l).comp f) v w)

#print axioms XuGap.SelectedSector.expand_left
#print axioms XuGap.SelectedSector.pair_rate
#print axioms XuGap.SelectedSector.intertwiner_derivative
end XuGap.SelectedSector
