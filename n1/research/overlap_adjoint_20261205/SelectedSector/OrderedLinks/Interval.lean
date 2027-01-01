import OrderedLinks.Blocks

/-! Use the scalar smooth representative to establish actual derivatives on every principal set of complete links. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ColumnWeights (Precision)
open PhysicalBlocks (MatrixBounds VectorBounds block vector colors)
open WeightedWindows (Both)
open Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff

variable {X : Type} [Fintype X] {m n N : ℕ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {η t D ρ B T : ℝ} {τ : X → ℝ} {d : X → X → ℝ}
    {U : (Fin n → ℝ) → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {Y : Config m → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {a : (Fin n → ℝ) → X × Fin 3 → ℝ} {b : Config m → X × Fin 3 → ℝ}

open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open WindowJets (factor shifted loss)
open WeightedWindows (lossCost)
variable [DecidableEq X] {I : Type} [Fintype I] [DecidableEq I]
    {μ M P H C σ r v : ℝ} {L : Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {O : NativeWindowRoster (X × Fin 3)}
    (p : Precision N 0 t D (fun z => τ z.1) (fun i j => d i.1 j.1) ρ μ M P T U a L)
    (q : WeightedWindows.Estimates N 0 t D (fun z => τ z.1) (fun i j => d i.1 j.1)
      σ r M P T C B H U a O)
    (e : U =ᶠ[𝓝 0] Y ∘ ordered (slots h) V t)
    (g : a =ᶠ[𝓝 0] b ∘ ordered (slots h) V t) (le : n ≤ N)

omit [DecidableEq X] in
include e le in
theorem from_both (hw : ∀ i, 0 < τ i) (hd : 0 ≤ D) (ht : 0 ≤ η)
    (geom : WindowJets.Geometry (fun i j : X × Fin 3 => d i.1 j.1))
    (w : Both N 0 η D (fun z => τ z.1) (fun i j => d i.1 j.1) ρ B U) :
    MatrixEstimate V t h η D τ d ρ B Y := by
  have u := PhysicalBlocks.block_control (τ := τ) (d := d) w geom ht hd hw
  obtain ⟨_,_,r⟩ := w
  exact matrix le (fun x => (hw x).le) u (fun i j => (r i j).1.plain.1) e

omit [Fintype X] [DecidableEq X] in
include g le in
theorem from_priced (hw : ∀ i, 0 < τ i)
    (w : ∀ i, WickJets.priced N 0 (D*τ i.1) (t*T) (fun y => a y i)) :
    VectorEstimate V t h D τ T b :=
  source le (fun x => (hw x).le) (PhysicalBlocks.vector_control w hw) (fun i => (w i).1) g

structure Interval (V : Config m) (t : ℝ) (h : Fin n → Link m → Fin 3 → ℝ)
    (D : ℝ) (τ : X → ℝ) (d : X → X → ℝ) (ρ μ M P T : ℝ)
    (Y : Config m → Matrix (X × Fin 3) (X × Fin 3) ℝ)
    (b : Config m → X × Fin 3 → ℝ) : Prop where
  low : (Y V - μ • 1).PosSemidef
  high : (M • (1 : Matrix (X × Fin 3) (X × Fin 3) ℝ) - Y V).PosSemidef
  gram : MatrixEstimate V t h t D τ d ρ P Y
  force : VectorEstimate V t h D τ T b

include p e g le in
theorem interval : Interval V t h D τ d ρ μ M P T Y b := by
  have hw (x : X) : 0 < τ x := zero_lt_one.trans_le (p.weight (x,0))
  have z : U 0 = Y V := by rw [e.eq_of_nhds,Function.comp_apply,center]
  refine ⟨?_,?_,from_both e le hw p.rate p.pos.le p.geometry ⟨L,p.price,p.matrix⟩,
    from_priced g le hw p.force⟩
  · rw [← z]
    exact p.lower
  rw [← z]
  exact p.upper

include p e g le in
theorem compressed (f : I ↪ X) : Interval V t h D (τ ∘ f) (fun i j => d (f i) (f j))
    ρ μ M P T (fun Z => (Y Z).submatrix (colors f) (colors f)) (fun Z => b Z ∘ colors f) :=
  interval (p.compress (colors f))
    (e.fun_comp (fun A => A.submatrix (colors f) (colors f))) (g.fun_comp (fun w => w ∘ colors f)) le

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.from_both
#print axioms XuGap.OrderedLinks.from_priced
#print axioms XuGap.OrderedLinks.Interval
#print axioms XuGap.OrderedLinks.interval
#print axioms XuGap.OrderedLinks.compressed
