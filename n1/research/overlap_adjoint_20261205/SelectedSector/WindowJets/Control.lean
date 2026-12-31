import WindowJets.Whole

/-! A common nonnegative envelope controls both endpoint sums and all the derivatives, including after multiplication and transposition. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}


def Control (K : ℕ) (u : E) (t D : ℝ) (d : G → G → ℝ) (σ P : ℝ)
    (U : E → Matrix G G ℝ) : Prop :=
  ∃ A : Matrix G G ℝ, Bounds d σ A P ∧
    ∀ i j, marked K u t D (A i j) (fun w => U w i j)

variable {V : E → Matrix G G ℝ}

omit [DecidableEq G] in
theorem Control.times (a : Control K u t D d σ P U) (b : Control K u t B d σ Q V)
    (g : Geometry d) (hs : 0 ≤ σ) :
    Control K u t (D+B) d σ (P*Q) (fun w => U w * V w) := by
  obtain ⟨A,p,e⟩ := a
  obtain ⟨R,q,f⟩ := b
  exact ⟨_,p.mul q g hs,product e f⟩

omit [DecidableEq G] in
theorem Control.flip (a : Control K u t D d σ P U) (g : Geometry d) :
    Control K u t D d σ P (fun w => (U w)ᵀ) := by
  obtain ⟨A,p,e⟩ := a
  exact ⟨_,p.transpose g,fun i j => e j i⟩

omit [DecidableEq G] in
theorem Control.sym (a : Control K u t D d σ P U) (ht : 0 ≤ t) (g : Geometry d) :
    Control K u t D d σ P (fun w => (1/2:ℝ) • (U w + (U w)ᵀ)) := by
  obtain ⟨A,p,e⟩ := a
  have s := (p.add (p.transpose g)).scale (show (0 : ℝ) ≤ 1/2 by norm_num)
  rw [show (1/2:ℝ)*(P+P) = P by ring] at s
  exact ⟨_,s,fun i j => (add (e i j) (e j i)).scale ht (by norm_num)⟩

omit [DecidableEq G] in
theorem Control.caps (a : Control K u t D d σ P U) (g : Geometry d) (hs : 0 ≤ σ) :
    0 ≤ P ∧ rowCap (U u) P ∧ colCap (U u) P := by
  obtain ⟨A,p,e⟩ := a
  exact ⟨p.cost,dominated g hs p (fun i j => cost (f := fun w => U w i j) (e i j).plain)⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Control
#print axioms XuGap.WindowJets.Control.times
#print axioms XuGap.WindowJets.Control.flip
#print axioms XuGap.WindowJets.Control.sym
#print axioms XuGap.WindowJets.Control.caps
