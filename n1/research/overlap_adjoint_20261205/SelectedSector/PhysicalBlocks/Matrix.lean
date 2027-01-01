import PhysicalBlocks.Collect

/-! The normalized block estimate includes both orientations at one initial link. Transfer to the original functions by equality of germs. -/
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

variable [Fintype X]

def MatrixBounds (N : ℕ) (u : E) (t D : ℝ) (τ : X → ℝ) (d : X → X → ℝ)
    (ρ P : ℝ) (U : E → Matrix (X × Fin 3) (X × Fin 3) ℝ) : Prop :=
  ∀ x, (∑ y, Real.exp (ρ*d x y) * (‖block U x y u‖ + ‖block U y x u‖) ≤ 3*(P+P)) ∧
    (∀ k, 1 ≤ k → k ≤ N → ((τ x)^k)⁻¹ * (∑ y, Real.exp (ρ*d x y) *
      (‖iteratedFDeriv ℝ k (block U x y) u‖ + ‖iteratedFDeriv ℝ k (block U y x) u‖))
      ≤ 3*(D^k*(t*(P+P))))

theorem block_control
    (h : Both N u t D (fun z => τ z.1) (fun i j => d i.1 j.1) ρ P U)
    (g : Geometry (fun i j : X × Fin 3 => d i.1 j.1))
    (ht : 0 ≤ t) (hd : 0 ≤ D) (hw : ∀ x, 0 < τ x) :
    MatrixBounds N u t D τ d ρ P U := by
  intro x
  have p (i : Fin 3) := h.normalized g ht hd (x,i) (hw x)
  refine ⟨collect (d := d) (f := fun i j => ‖U u i j‖) (F := fun a b => ‖block U a b u‖)
    (fun _ _ => matrix_norm _) x (fun i => (p i).1),?_⟩
  intro k lo hi
  have hp := pow_pos (hw x) k
  have q (i : Fin 3) := (inv_mul_le_iff₀ hp).mp ((p i).2 k lo hi)
  obtain ⟨_,_,entries⟩ := h
  have smooth' (a b : X) : ContDiff ℝ N (block U a b) :=
    smooth a b fun i j => (entries (a,i) (b,j)).1.plain.1
  rw [inv_mul_le_iff₀ hp]
  refine (collect (d := d) (ρ := ρ)
    (f := fun i j => ‖iteratedFDeriv ℝ k (fun w => U w i j) u‖)
    (F := fun a b => ‖iteratedFDeriv ℝ k (block U a b) u‖)
    (fun a b => block_norm a b hi (smooth' a b)) x q).trans_eq ?_
  ring

theorem MatrixBounds.transfer (h : MatrixBounds N u t D τ d ρ P U)
    (eq : U =ᶠ[𝓝 u] V) : MatrixBounds N u t D τ d ρ P V := by
  intro x
  have e (a b : X) : block V a b u = block U a b u := by
    unfold block
    rw [eq.eq_of_nhds]
  simpa only [e,block_germ eq.symm] using h x

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.MatrixBounds
#print axioms XuGap.PhysicalBlocks.block_control
#print axioms XuGap.PhysicalBlocks.MatrixBounds.transfer
