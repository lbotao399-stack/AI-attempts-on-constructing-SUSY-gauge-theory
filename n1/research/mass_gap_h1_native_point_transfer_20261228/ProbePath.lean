import D4Bridge.SpinPass

/-! Uniqueness of paths with entire scalar readings. No topology is imposed on the field-label space. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def probeEntire (f : ℂ → V) : Prop :=
  ∀ ℓ : V →ₗ[ℂ] ℂ, Differentiable ℂ (fun z => ℓ (f z))

theorem probeEntire.unique {f g : ℂ → V} (a : probeEntire f) (b : probeEntire g)
    (e : ∀ t : ℝ, f t = g t) : f = g := by
  funext z
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro p
  rw [map_sub,sub_eq_zero]
  exact congrFun (entire_real_axis (a p) (b p) (fun t => by rw [e])) z

theorem probeEntire.add {f g : ℂ → V} (a : probeEntire f) (b : probeEntire g) :
    probeEntire (fun z => f z + g z) := by
  intro p
  simp only [map_add]
  exact (a p).add (b p)

theorem probeEntire.smul {f : ℂ → V} {h : ℂ → ℂ}
    (a : probeEntire f) (b : Differentiable ℂ h) : probeEntire (fun z => h z • f z) := by
  intro p
  simp only [map_smul,smul_eq_mul]
  exact b.mul (a p)

theorem probeEntire.linear {f : ℂ → V} (a : probeEntire f) (M : V →ₗ[ℂ] W) :
    probeEntire (fun z => M (f z)) := fun p => a (p.comp M)

theorem probe_coordinates {I : Type} [Fintype I] {f : ℂ → I → ℂ}
    (a : ∀ i, Differentiable ℂ (fun z => f z i)) : probeEntire f := by
  classical
  intro p
  have h (z : ℂ) : f z = ∑ i, f z i • (fun j : I => if i = j then (1:ℂ) else 0) := by
    ext j
    simp [Finset.sum_apply]
  conv => arg 2; ext z; rw [h z,map_sum]; simp only [map_smul,smul_eq_mul]
  exact Differentiable.sum (fun i _ => (a i).mul_const _)

theorem pure_entire {L A : ℂ → Module.End ℂ WeylPair} (left : spinEntire L)
    (right : spinEntire A) (m n : ℕ) (u d : WeylPair) :
    probeEntire (fun z => spinPairPower m n (L z u) (A z d)) := by
  apply probe_coordinates
  intro i
  exact (((left u 0).pow _).mul ((left u 1).pow _)).mul
    (((right d 0).pow _).mul ((right d 1).pow _))

#print axioms XuGap.NativeSchwartz.probeEntire
#print axioms XuGap.NativeSchwartz.probeEntire.unique
#print axioms XuGap.NativeSchwartz.probeEntire.add
#print axioms XuGap.NativeSchwartz.probeEntire.smul
#print axioms XuGap.NativeSchwartz.probeEntire.linear
#print axioms XuGap.NativeSchwartz.probe_coordinates
#print axioms XuGap.NativeSchwartz.pure_entire
end XuGap.NativeSchwartz
