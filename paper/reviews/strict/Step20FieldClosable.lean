import Step19MomentumDomain

namespace Paper
open Matrix Complex Filter
open scoped SchwartzMap InnerProductSpace Topology
noncomputable section
set_option simprocs false

/-- Pointwise complex conjugation preserves the actual Schwartz space,
viewed as a real-linear continuous map. -/
def conjugateTest (f : 𝓢(Space,ℂ)) : 𝓢(Space,ℂ) :=
  f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem conjugateTest_apply (f : 𝓢(Space,ℂ)) (x : Space) :
    conjugateTest f x = star (f x) := rfl

/-- The actual finite Majorana adjoint combination acts on the same
field domain; the exact finite Field type (including redundant
antisymmetric slots) is retained. -/
def fieldAdjointVector (T : QuantumTheory) (l : Field) (f : 𝓢(Space,ℂ))
    (χ : T.domain) : T.domain :=
  ∑ m, conjugation l m • T.field m (conjugateTest f) χ

theorem actual_field_adjointVector {T : QuantumTheory} (h : IsWightman T)
    (l : Field) (f : 𝓢(Space,ℂ)) (ψ χ : T.domain) :
    ⟪(T.field l f ψ:T.H),(χ:T.H)⟫_ℂ =
    ⟪(ψ:T.H),(fieldAdjointVector T l f χ:T.H)⟫_ℂ := by
  rw [h.adjoint l f (conjugateTest f) ψ χ (conjugateTest_apply f)]
  simp only [fieldAdjointVector, Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right]

/-- Sequential zero-graph condition for all literal smeared fields,
using their actual matrix adjoints and cyclic dense domain. -/
theorem actual_field_closable {T : QuantumTheory} (h : IsWightman T)
    (l : Field) (f : 𝓢(Space,ℂ)) (ψ : ℕ → T.domain) (v : T.H)
    (hf : Tendsto (fun n => (ψ n:T.H)) atTop (𝓝 0))
    (hg : Tendsto (fun n => (T.field l f (ψ n):T.H)) atTop (𝓝 v)) :
    v = 0 := by
  have hor (χ : T.domain) : ⟪v,(χ:T.H)⟫_ℂ = 0 := by
    have h1 : Tendsto (fun n => ⟪(T.field l f (ψ n):T.H),(χ:T.H)⟫_ℂ)
        atTop (𝓝 ⟪v,(χ:T.H)⟫_ℂ) := hg.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ⟪(ψ n:T.H),(fieldAdjointVector T l f χ:T.H)⟫_ℂ)
        atTop (𝓝 0) := by
      simpa only [inner_zero_left] using hf.inner (tendsto_const_nhds (x := (fieldAdjointVector T l f χ:T.H)))
    have he : (fun n => ⟪(T.field l f (ψ n):T.H),(χ:T.H)⟫_ℂ) =
        fun n => ⟪(ψ n:T.H),(fieldAdjointVector T l f χ:T.H)⟫_ℂ :=
      funext fun n => actual_field_adjointVector h l f (ψ n) χ
    rw [he] at h1
    exact tendsto_nhds_unique h1 h2
  let S : Set T.H := {χ | ⟪v,χ⟫_ℂ = 0}
  have hs : IsClosed S := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have sub : (T.domain : Set T.H) ⊆ S := fun χ hχ => hor ⟨χ,hχ⟩
  have full := closure_minimal sub hs
  rw [(actual_domain_dense h).closure_eq] at full
  exact inner_self_eq_zero.mp (full (Set.mem_univ v))

end
end Paper
#print axioms Paper.conjugateTest
#print axioms Paper.fieldAdjointVector
#print axioms Paper.actual_field_adjointVector
#print axioms Paper.actual_field_closable
