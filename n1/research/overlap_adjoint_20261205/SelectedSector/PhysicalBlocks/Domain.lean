import PhysicalBlocks.Vector

/-! A principal set of links retains every color and every original row crossing its boundary. The results hold for the actual germ on this domain. -/
namespace XuGap.PhysicalBlocks
noncomputable section
open scoped BigOperators

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff
open ColumnWeights (Precision Endpoints)
open WeightedWindows (Both)
open WindowJets (Bounds Geometry)
open WickJets (priced)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} {u : E} {k N : ℕ} {t D ρ P T : ℝ}
    {τ : X → ℝ} {d : X → X → ℝ}
    {U V : E → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {a b : E → X × Fin 3 → ℝ}
open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open WindowJets (factor shifted loss)
open WeightedWindows (lossCost)
variable [Fintype X] [DecidableEq X] {Y : Type} [Fintype Y] [DecidableEq Y]
    {μ M B H C σ r v : ℝ} {L : Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {O : NativeWindowRoster (X × Fin 3)}
    (p : Precision N u t D (fun z => τ z.1) (fun i j => d i.1 j.1) ρ μ M P T U a L)
    (q : WeightedWindows.Estimates N u t D (fun z => τ z.1) (fun i j => d i.1 j.1)
      σ r M P T C B H U a O)
    (eq : U =ᶠ[𝓝 u] V) (same : a =ᶠ[𝓝 u] b)

def colors (e : Y ↪ X) : Y × Fin 3 ↪ X × Fin 3 :=
  ⟨fun z => (e z.1,z.2),by
    intro i j h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun z : X × Fin 3 => z.2) h)⟩

structure Interval (N : ℕ) (u : E) (t D : ℝ) (τ : X → ℝ) (d : X → X → ℝ)
    (ρ μ M P T : ℝ) (V : E → Matrix (X × Fin 3) (X × Fin 3) ℝ)
    (b : E → X × Fin 3 → ℝ) : Prop where
  lower : (V u - μ • 1).PosSemidef
  upper : (M • (1 : Matrix (X × Fin 3) (X × Fin 3) ℝ) - V u).PosSemidef
  gram : MatrixBounds N u t D τ d ρ P V
  source : VectorBounds N u t D τ T b

include p eq same in
theorem interval : Interval N u t D τ d ρ μ M P T V b := by
  have hw (x : X) : 0 < τ x := zero_lt_one.trans_le (p.weight (x,0))
  have h : Both N u t D (fun z => τ z.1) (fun i j => d i.1 j.1) ρ P U :=
    ⟨_,p.price,p.matrix⟩
  refine ⟨?_,?_,matrix_control h p.geometry p.pos.le p.rate hw eq,
    (vector_control p.force hw).transfer same⟩
  · rw [← eq.eq_of_nhds]
    exact p.lower
  rw [← eq.eq_of_nhds]
  exact p.upper

include p eq same in
theorem compressed (e : Y ↪ X) :
    Interval N u t D (τ ∘ e) (fun i j => d (e i) (e j)) ρ μ M P T
      (fun w => (V w).submatrix (colors e) (colors e)) (fun w => b w ∘ colors e) :=
  interval (τ := τ ∘ e) (d := fun i j => d (e i) (e j)) (p.compress (colors e))
    (eq.fun_comp (fun A => A.submatrix (colors e) (colors e)))
    (same.fun_comp (fun y => y ∘ colors e))

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.colors
#print axioms XuGap.PhysicalBlocks.Interval
#print axioms XuGap.PhysicalBlocks.interval
#print axioms XuGap.PhysicalBlocks.compressed
