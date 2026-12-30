import Step20WordAdjoint

namespace Paper
open Matrix Complex Filter
open scoped SchwartzMap InnerProductSpace Topology
noncomputable section
set_option simprocs false

abbrev FieldWord := List (Field × 𝓢(Space,ℂ))

/-- Arbitrary finite complex linear combinations of actual field words
act on the same invariant domain. -/
def wordPolynomial (T : QuantumTheory) {n : ℕ} (w : Fin n → FieldWord)
    (a : Fin n → ℂ) (ψ : T.domain) : T.domain :=
  ∑ i, a i • T.word (w i) ψ

def wordPolynomialAdjoint (T : QuantumTheory) {n : ℕ} (w : Fin n → FieldWord)
    (a : Fin n → ℂ) (χ : T.domain) : T.domain :=
  ∑ i, star (a i) • wordAdjointVector T (w i) χ

theorem actual_polynomial_adjointVector {T : QuantumTheory} (h : IsWightman T)
    {n : ℕ} (w : Fin n → FieldWord) (a : Fin n → ℂ) (ψ χ : T.domain) :
    ⟪(wordPolynomial T w a ψ:T.H),(χ:T.H)⟫_ℂ =
    ⟪(ψ:T.H),(wordPolynomialAdjoint T w a χ:T.H)⟫_ℂ := by
  simp only [wordPolynomial,wordPolynomialAdjoint,Submodule.coe_sum,Submodule.coe_smul,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,actual_word_adjointVector h]
  rfl

/-- The actual finite word is a complex linear operator on the domain. -/
def wordLinear (T : QuantumTheory) (w : FieldWord) : T.domain →ₗ[ℂ] T.domain :=
  match w with
  | [] => LinearMap.id
  | e :: v => (T.field e.1 e.2).comp (wordLinear T v)

theorem wordLinear_apply (T : QuantumTheory) (w : FieldWord) (ψ : T.domain) :
    wordLinear T w ψ = T.word w ψ := by
  induction w with
  | nil => rfl
  | cons e v ih =>
    change T.field e.1 e.2 (wordLinear T v ψ) = T.field e.1 e.2 (T.word v ψ)
    rw [ih]

def wordPolynomialLinear (T : QuantumTheory) {n : ℕ} (w : Fin n → FieldWord)
    (a : Fin n → ℂ) : T.domain →ₗ[ℂ] T.domain :=
  ∑ i, a i • wordLinear T (w i)

theorem wordPolynomialLinear_apply (T : QuantumTheory) {n : ℕ} (w : Fin n → FieldWord)
    (a : Fin n → ℂ) (ψ : T.domain) :
    wordPolynomialLinear T w a ψ = wordPolynomial T w a ψ := by
  simp [wordPolynomialLinear,wordPolynomial,wordLinear_apply]

/-- Sequential zero-graph condition for the entire algebraic polynomial
field carrier on the literal cyclic domain. -/
theorem actual_polynomial_closable {T : QuantumTheory} (h : IsWightman T)
    {n : ℕ} (w : Fin n → FieldWord) (a : Fin n → ℂ) (ψ : ℕ → T.domain) (v : T.H)
    (hf : Tendsto (fun n => (ψ n:T.H)) atTop (𝓝 0))
    (hg : Tendsto (fun n => (wordPolynomial T w a (ψ n):T.H)) atTop (𝓝 v)) :
    v = 0 := by
  have hor (χ : T.domain) : ⟪v,(χ:T.H)⟫_ℂ = 0 := by
    have h1 : Tendsto (fun n => ⟪(wordPolynomial T w a (ψ n):T.H),(χ:T.H)⟫_ℂ)
        atTop (𝓝 ⟪v,(χ:T.H)⟫_ℂ) := hg.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ⟪(ψ n:T.H),(wordPolynomialAdjoint T w a χ:T.H)⟫_ℂ)
        atTop (𝓝 0) := by
      simpa only [inner_zero_left] using hf.inner (tendsto_const_nhds (x := (wordPolynomialAdjoint T w a χ:T.H)))
    have he : (fun n => ⟪(wordPolynomial T w a (ψ n):T.H),(χ:T.H)⟫_ℂ) =
        fun n => ⟪(ψ n:T.H),(wordPolynomialAdjoint T w a χ:T.H)⟫_ℂ :=
      funext fun n => actual_polynomial_adjointVector h w a (ψ n) χ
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
#print axioms Paper.wordPolynomial
#print axioms Paper.wordPolynomialAdjoint
#print axioms Paper.actual_polynomial_adjointVector
#print axioms Paper.actual_polynomial_closable
#print axioms Paper.wordPolynomialLinear_apply
