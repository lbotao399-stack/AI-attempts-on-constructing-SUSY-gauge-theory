import Step20FieldClosable

namespace Paper
open Matrix Complex Filter
open scoped SchwartzMap InnerProductSpace Topology
noncomputable section
set_option simprocs false

/-- Reverse operator order in the true finite word adjoint, while the
actual field adjoint is represented by its finite label combination.
No change of Grassmann/fermion order beyond adjoint reversal. -/
def wordAdjointVector (T : QuantumTheory) (w : List (Field × 𝓢(Space,ℂ)))
    (χ : T.domain) : T.domain :=
  w.foldl (fun χ e => fieldAdjointVector T e.1 e.2 χ) χ

theorem actual_word_adjointVector {T : QuantumTheory} (h : IsWightman T)
    (w : List (Field × 𝓢(Space,ℂ))) (ψ χ : T.domain) :
    ⟪(T.word w ψ:T.H),(χ:T.H)⟫_ℂ =
    ⟪(ψ:T.H),(wordAdjointVector T w χ:T.H)⟫_ℂ := by
  induction w generalizing χ with
  | nil => rfl
  | cons e w ih =>
    change ⟪(T.field e.1 e.2 (T.word w ψ):T.H),(χ:T.H)⟫_ℂ =
      ⟪(ψ:T.H),(wordAdjointVector T w (fieldAdjointVector T e.1 e.2 χ):T.H)⟫_ℂ
    rw [actual_field_adjointVector h, ih]

/-- Every actual finite product of smeared fields has the sequential
zero-graph criterion on the common dense field domain. -/
theorem actual_word_closable {T : QuantumTheory} (h : IsWightman T)
    (w : List (Field × 𝓢(Space,ℂ))) (ψ : ℕ → T.domain) (v : T.H)
    (hf : Tendsto (fun n => (ψ n:T.H)) atTop (𝓝 0))
    (hg : Tendsto (fun n => (T.word w (ψ n):T.H)) atTop (𝓝 v)) :
    v = 0 := by
  have hor (χ : T.domain) : ⟪v,(χ:T.H)⟫_ℂ = 0 := by
    have h1 : Tendsto (fun n => ⟪(T.word w (ψ n):T.H),(χ:T.H)⟫_ℂ)
        atTop (𝓝 ⟪v,(χ:T.H)⟫_ℂ) := hg.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ⟪(ψ n:T.H),(wordAdjointVector T w χ:T.H)⟫_ℂ)
        atTop (𝓝 0) := by
      simpa only [inner_zero_left] using hf.inner (tendsto_const_nhds (x := (wordAdjointVector T w χ:T.H)))
    have he : (fun n => ⟪(T.word w (ψ n):T.H),(χ:T.H)⟫_ℂ) =
        fun n => ⟪(ψ n:T.H),(wordAdjointVector T w χ:T.H)⟫_ℂ :=
      funext fun n => actual_word_adjointVector h w (ψ n) χ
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
#print axioms Paper.wordAdjointVector
#print axioms Paper.actual_word_adjointVector
#print axioms Paper.actual_word_closable
