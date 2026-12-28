import D4Bridge.SpinGluing

/-! Finite coefficient sums in the actual spin matrix and its conjugate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

def spinPolynomial (B : SpinKinematics Z.action) (f : Λ → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → List SpinEntry) (c : I → ℂ),
    ∀ g, f g = ∑ i, spinMonomial (B.matrix g) (w i) * c i

theorem spin_append (M : Module.End ℂ WeylPair) (a b : List SpinEntry) :
    spinMonomial M (a ++ b) = spinMonomial M a * spinMonomial M b := by
  induction a with
  | nil => simp [spinMonomial]
  | cons i a ih =>
    change spinEntry M i * spinMonomial M (a ++ b) = (spinEntry M i * spinMonomial M a) * _
    rw [ih,mul_assoc]

theorem spin_scalar (B : SpinKinematics Z.action) (x : ℂ) :
    spinPolynomial B (fun _ => x) := by
  exact ⟨Unit,inferInstance,fun _ => [],fun _ => x,fun g => by simp [spinMonomial]⟩

theorem spin_poly_add {f g : Λ → ℂ} (a : spinPolynomial B f) (b : spinPolynomial B g) :
    spinPolynomial B (f+g) := by
  obtain ⟨I,i,w,c,h⟩ := a
  obtain ⟨K,k,v,d,u⟩ := b
  refine ⟨I ⊕ K,inferInstance,Sum.elim w v,Sum.elim c d,fun l => ?_⟩
  simp [Fintype.sum_sum_type,h,u]

theorem spin_poly_mul {f g : Λ → ℂ} (a : spinPolynomial B f) (b : spinPolynomial B g) :
    spinPolynomial B (f*g) := by
  obtain ⟨I,i,w,c,h⟩ := a
  obtain ⟨K,k,v,d,u⟩ := b
  refine ⟨I × K,inferInstance,fun x => w x.1 ++ v x.2,fun x => c x.1 * d x.2,fun l => ?_⟩
  rw [Pi.mul_apply,h,u,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [spin_append]
  ring

def spinAlgebra (B : SpinKinematics Z.action) : Subalgebra ℂ (Λ → ℂ) where
  carrier := {f | spinPolynomial B f}
  add_mem' := spin_poly_add
  mul_mem' := spin_poly_mul
  one_mem' := spin_scalar B 1
  zero_mem' := spin_scalar B 0
  algebraMap_mem' x := spin_scalar B x

#print axioms XuGap.NativeSchwartz.spinPolynomial
#print axioms XuGap.NativeSchwartz.spin_append
#print axioms XuGap.NativeSchwartz.spin_scalar
#print axioms XuGap.NativeSchwartz.spin_poly_add
#print axioms XuGap.NativeSchwartz.spin_poly_mul
#print axioms XuGap.NativeSchwartz.spinAlgebra
end XuGap.NativeSchwartz
