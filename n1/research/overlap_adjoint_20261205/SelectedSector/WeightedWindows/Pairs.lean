import WeightedWindows.Products

/-! The endpoint estimate is preserved by transpose and symmetrization. Retain both weighted sums in the normalized bound. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open ColumnWeights (Endpoints Precision)
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

variable [Fintype G] {U : E → Matrix G G ℝ} {d : G → G → ℝ} {ρ : ℝ}

theorem Both.left (p : Both N u t D τ d ρ P U) : Control N u t D τ d ρ P U := by
  obtain ⟨A,a,e⟩ := p
  exact ⟨A,a,fun i j => (e i j).1⟩

theorem Both.flip (p : Both N u t D τ d ρ P U) (g : Geometry d) :
    Both N u t D τ d ρ P (fun w => (U w)ᵀ) := by
  obtain ⟨A,a,e⟩ := p
  exact ⟨_,a.transpose g,e.flip⟩

theorem Both.sym (p : Both N u t D τ d ρ P U) (ht : 0 ≤ t) (g : Geometry d) :
    Both N u t D τ d ρ P (fun w => (1/2:ℝ) • (U w + (U w)ᵀ)) := by
  obtain ⟨A,a,e⟩ := p
  have b := (a.add (a.transpose g)).scale (show (0 : ℝ) ≤ 1/2 by norm_num)
  rw [show (1/2:ℝ)*(P+P) = P by ring] at b
  refine ⟨_,b,fun i j => ?_⟩
  exact ⟨(WindowJets.add (e i j).1 (e i j).2).scale ht (by norm_num),
    (WindowJets.add (e i j).2 (e i j).1).scale ht (by norm_num)⟩

theorem Both.normalized (p : Both N u t D τ d ρ P U) (g : Geometry d)
    (ht : 0 ≤ t) (hd : 0 ≤ D) (i : G) (hi : 0 < τ i) :
    (∑ a, Real.exp (ρ*d i a) * (‖U u i a‖ + ‖U u a i‖) ≤ P+P) ∧
    (∀ k, 1 ≤ k → k ≤ N → ((τ i)^k)⁻¹ * (∑ a, Real.exp (ρ*d i a) *
      (‖iteratedFDeriv ℝ k (fun w => U w i a) u‖ +
       ‖iteratedFDeriv ℝ k (fun w => U w a i) u‖)) ≤ D^k*(t*(P+P))) := by
  obtain ⟨A,a,e⟩ := p
  exact ⟨e.value a g i,fun _ lo hi' => e.normalized a g ht hd i hi lo hi'⟩

theorem Both.restrict [Fintype I] (p : Both N u t D τ d ρ P U) (e : I ↪ G) :
    Both N u t D (τ ∘ e) (fun i a => d (e i) (e a)) ρ P (fun w => (U w).submatrix e e) := by
  obtain ⟨A,a,f⟩ := p
  exact ⟨_,ColumnWeights.restrict_bounds a e,f.restrict e⟩

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.Both.left
#print axioms XuGap.WeightedWindows.Both.flip
#print axioms XuGap.WeightedWindows.Both.sym
#print axioms XuGap.WeightedWindows.Both.normalized
#print axioms XuGap.WeightedWindows.Both.restrict
