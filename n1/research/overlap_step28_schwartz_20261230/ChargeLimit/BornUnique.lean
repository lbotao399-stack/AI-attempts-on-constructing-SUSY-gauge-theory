import ChargeLimit.BornPhase
import ChargeLimit.BornVariation

/-! Uniqueness up to one phase includes the actual operators
on the original domain and the transformation coefficient w. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical LatticeWard
variable {R : QuantumTheory} {q : 𝓢(Points 2,ℂ)} {z y t : ℂ}
variable {A B : Supersymmetry R}

lemma action_scale (W : IsWightman R) (hi : Physical.Connected (kin W))
    (hz : B.z = t * A.z) (hy : B.y = t * A.y) : B.w = t * A.w := by
  obtain ⟨α,f,_,u,v,he⟩ := variation_witness W hi A
  apply mul_right_cancel₀ he
  rw [← transformation_eq B,mul_assoc,← transformation_eq A,mul_sub,
    charge_scale W hz hy,charge_scale W hz hy,inner_smul_right,inner_smul_right]

structure Phase (A B : Supersymmetry R) (t : ℂ) : Prop where
  unit : ‖t‖ = 1
  z : B.z = t * A.z
  y : B.y = t * A.y
  w : B.w = t * A.w
  Q : ∀ α v, B.Q α v = t • A.Q α v
  adj : ∀ α v, B.Qstar α v = star t • A.Qstar α v

theorem parallel_phase (W : IsWightman R) (hi : Physical.Connected (kin W))
    (hz : B.z = t * A.z) (hy : B.y = t * A.y) : Phase A B t :=
  ⟨unimodular W hi hz hy,hz,hy,action_scale W hi hz hy,charge_scale W hz hy,
    adjoint_scale W hz hy⟩

theorem Witness.phase (h : Witness (sector R) q) (W : IsWightman R)
    (hi : Physical.Connected (kin W)) (A B : Supersymmetry R) :
    ∃! t : ℂ, Phase A B t := by
  obtain ⟨t,hz,hy⟩ := h.parallel W hi A B
  refine ⟨t,parallel_phase W hi hz hy,fun u hu => ?_⟩
  exact mul_right_cancel₀ (h.nonzero W hi A) (hu.z.symm.trans hz)

lemma ext_charges (hz : A.z = B.z) (hy : A.y = B.y) (hw : A.w = B.w)
    (hQ : A.Q = B.Q) (ha : A.Qstar = B.Qstar) : A = B := by
  cases A
  cases B
  simp only at hz hy hw hQ ha
  subst_vars
  rfl

theorem Phase.unique (h : Phase A B t) (hw : A.w = B.w) : A = B := by
  have ht : t = 1 := mul_right_cancel₀ A.w_ne (h.w.symm.trans (hw.symm.trans (one_mul _).symm))
  subst t
  refine ext_charges (by simpa using h.z.symm) (by simpa using h.y.symm) hw ?_ ?_
  · exact funext fun α => LinearMap.ext fun v => by simpa using (h.Q α v).symm
  exact funext fun α => LinearMap.ext fun v => by simpa using (h.adj α v).symm

end ChargeLimit.Born
