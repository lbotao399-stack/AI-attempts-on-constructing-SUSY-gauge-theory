import WeightedWindows.Principal

/-! A product moves only the second factor. The first entry carries the cost of reaching the intermediate site. -/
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

variable [Fintype G] {U V : E → Matrix G G ℝ}
    {d : G → G → ℝ} {ρ β σ C : ℝ}

def Left (N : ℕ) (u : E) (t D : ℝ) (τ : G → ℝ)
    (U : E → Matrix G G ℝ) (A : Matrix G G ℝ) : Prop :=
  ∀ i a, marked N u t (D*τ i) (A i a) (fun w => U w i a)

theorem Left.multiply (p : Left N u t D τ U A) (q : Left N u t B τ V R)
    (s : Travel N τ Z) (ht : 0 ≤ t) (hb : 0 ≤ B) :
    Left N u t (D+B) τ (fun w => U w * V w) (pay Z A*R) := by
  intro i a
  rw [add_mul]
  have e (k : G) : marked N u t (D*τ i+B*τ i) (pay Z A i k*R k a)
      (fun w => U w i k * V w k a) := by
    have b := (p i k).mul (s.linear ht hb le_rfl i k (q k a))
    rw [mul_left_comm,← mul_assoc] at b
    exact b
  exact WindowJets.total _ _ e

def Control (N : ℕ) (u : E) (t D : ℝ) (τ : G → ℝ)
    (d : G → G → ℝ) (ρ P : ℝ) (U : E → Matrix G G ℝ) : Prop :=
  ∃ A, Bounds d ρ A P ∧ Left N u t D τ U A

def Both (N : ℕ) (u : E) (t D : ℝ) (τ : G → ℝ)
    (d : G → G → ℝ) (ρ P : ℝ) (U : E → Matrix G G ℝ) : Prop :=
  ∃ A, Bounds d ρ A P ∧ Endpoints N u t D τ U A

theorem Control.shrink (p : Control N u t D τ d ρ P U) (g : Geometry d) (le : β ≤ ρ) :
    Control N u t D τ d β P U := by
  obtain ⟨A,a,e⟩ := p
  exact ⟨_,a.shrink g le,e⟩

theorem Control.mul (p : Control N u t D τ d ρ P U) (q : Control N u t B τ d β Q V)
    (s : Travel N τ (toll d σ C)) (ht : 0 ≤ t) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (g : Geometry d) (lo : 0 ≤ β) (le : σ+β ≤ ρ) :
    Control N u t (D+B) τ d β (C*P*Q) (fun w => U w * V w) := by
  obtain ⟨A,a,e⟩ := p
  obtain ⟨R,b,f⟩ := q
  exact ⟨_,(paid_bounds a g hc le).mul b g lo,e.multiply f s ht hb⟩

theorem Control.both (p : Control N u t D τ d ρ P U) (s : Travel N τ (toll d σ C))
    (ht : 0 ≤ t) (hd : 0 ≤ D) (hc : 0 ≤ C) (g : Geometry d) (le : σ+β ≤ ρ) :
    Both N u t D τ d β (C*P) U := by
  obtain ⟨A,a,e⟩ := p
  refine ⟨_,paid_bounds a g hc le,fun i j =>
    ⟨(e i j).expand ht (mul_nonneg hd (s.nn i)) le_rfl (s.enlarge a.nn i j),?_⟩⟩
  have b := s.linear ht hd le_rfl i j (e j i)
  simpa only [pay,toll,g.symm i j] using b

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.Left
#print axioms XuGap.WeightedWindows.Left.multiply
#print axioms XuGap.WeightedWindows.Control
#print axioms XuGap.WeightedWindows.Both
#print axioms XuGap.WeightedWindows.Control.shrink
#print axioms XuGap.WeightedWindows.Control.mul
#print axioms XuGap.WeightedWindows.Control.both
