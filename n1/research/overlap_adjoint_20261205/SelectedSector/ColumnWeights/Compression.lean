import ColumnWeights.Normalized

/-! A spectral interval and mixed derivative estimates for the same positive completed matrix and affine source. All bounds survive arbitrary injective restrictions. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open WindowJets (marked Bounds)
open WickJets (priced)
open Matrix Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k : ℕ} {x : E} {t D ρ B : ℝ}
    {G I : Type} [Fintype G] [Fintype I] {d : G → G → ℝ} {τ : G → ℝ}
    {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}
    [DecidableEq G] [DecidableEq I] {μ M T : ℝ} {j : E → G → ℝ}

structure Precision (N : ℕ) (x : E) (t D : ℝ) (τ : G → ℝ)
    (d : G → G → ℝ) (ρ μ M B T : ℝ) (U : E → Matrix G G ℝ)
    (j : E → G → ℝ) (L : Matrix G G ℝ) : Prop where
  geometry : WindowJets.Geometry d
  decay : 0 < ρ
  floor : 0 < μ
  high : μ < M
  pos : 0 < t
  small : t ≤ 1
  rate : 0 ≤ D
  weight : ∀ i, 1 ≤ τ i
  constant : 0 ≤ T
  lower : (U x - μ • (1 : Matrix G G ℝ)).PosSemidef
  upper : (M • (1 : Matrix G G ℝ) - U x).PosSemidef
  center : ∃ R, Bounds d ρ R M ∧ ∀ i a, ‖U x i a‖ ≤ R i a
  price : Bounds d ρ L B
  matrix : Endpoints N x t D τ U L
  force : ∀ i, priced N x (D*τ i) (t*T) (fun w => j w i)

variable (h : Precision N x t D τ d ρ μ M B T U j L)

include h in
theorem Precision.compress (e : I ↪ G) :
    Precision N x t D (τ ∘ e) (fun i j => d (e i) (e j)) ρ μ M B T
      (fun w => (U w).submatrix e e) (fun w => j w ∘ e) (L.submatrix e e) := by
  have b := ActualPrincipalGramSpectral851.actualPrincipalBounds _ e _ _ h.lower h.upper
  obtain ⟨R,c,v⟩ := h.center
  exact ⟨restrict_geometry h.geometry e,h.decay,h.floor,h.high,h.pos,h.small,h.rate,
    fun i => h.weight (e i),h.constant,b.1,b.2,
    ⟨_,restrict_bounds c e,fun i a => v (e i) (e a)⟩,restrict_bounds h.price e,
    h.matrix.restrict e,fun i => h.force (e i)⟩

include h in
theorem Precision.normalized (i : G) :
    (∑ r, Real.exp (ρ*d i r) * (‖U x i r‖ + ‖U x r i‖) ≤ B+B) ∧
    (∀ k, 1 ≤ k → k ≤ N →
      ((τ i)^k)⁻¹ * (∑ r, Real.exp (ρ*d i r) *
        (‖iteratedFDeriv ℝ k (fun w => U w i r) x‖ +
         ‖iteratedFDeriv ℝ k (fun w => U w r i) x‖)) ≤ D^k*(t*(B+B))) ∧
    (∀ k, k ≤ N → ((τ i)^k)⁻¹ * ‖iteratedFDeriv ℝ k (fun w => j w i) x‖ ≤ D^k*(t*T)) :=
  ⟨h.matrix.value h.price h.geometry i,fun _ lo up => h.matrix.normalized h.price h.geometry
    h.pos.le h.rate i (zero_lt_one.trans_le (h.weight i)) lo up,
    fun _ up => normalized_force (zero_lt_one.trans_le (h.weight i)) (h.force i) up⟩

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.Precision
#print axioms XuGap.ColumnWeights.Precision.compress
#print axioms XuGap.ColumnWeights.Precision.normalized
