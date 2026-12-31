import ChargeLimit.ScreenMoves

/-! Continuity in the two complex mixing coefficients, including conjugation for the right action. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
variable {ι : Type} {l : Filter ι} {x y' : ι → Formal} {u v : Formal}
variable {A C : ι → GNS.End} {a c : GNS.End} {r : ι → ℂ}

variable {Z Y : ι → ℂ}

lemma moves_current (hz : Tendsto Z l (𝓝 z)) (hy : Tendsto Y l (𝓝 y))
    (μ α : Fin 4) (f : Test) :
    Moves l (fun i => Ward.current (Z i) (Y i) μ α f) (Ward.current z y μ α f) := by
  unfold Ward.current
  refine moves_sum fun ρ => moves_sum fun σ => moves_sum fun β => ?_
  apply (constant _).smul
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact (hz.mul_const _).add (hy.mul_const _)

lemma moves_adjoint (hz : Tendsto Z l (𝓝 z)) (hy : Tendsto Y l (𝓝 y))
    (μ α : Fin 4) (f : Test) :
    Moves l (fun i => Ward.currentAdj (Z i) (Y i) μ α f) (Ward.currentAdj z y μ α f) := by
  unfold Ward.currentAdj
  refine moves_sum fun ρ => moves_sum fun σ => moves_sum fun β => ?_
  apply (constant _).smul
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((hz.mul_const _).add (hy.mul_const _)).star

lemma moves_left (hz : Tendsto Z l (𝓝 z)) (hy : Tendsto Y l (𝓝 y))
    (α : Fin 2) (n : ℕ) :
    Moves l (fun i => Ward.left (Z i) (Y i) α n) (Ward.left z y α n) :=
  moves_current hz hy 3 (Fin.castAdd 2 α) (standard n)

lemma moves_right (hz : Tendsto Z l (𝓝 z)) (hy : Tendsto Y l (𝓝 y))
    (α : Fin 2) (n : ℕ) :
    Moves l (fun i => Ward.right (Z i) (Y i) α n) (Ward.right z y α n) :=
  moves_adjoint hz hy 3 (Fin.castAdd 2 α) (standard n)

lemma moves_clock (hz : Tendsto Z l (𝓝 z)) (hy : Tendsto Y l (𝓝 y)) :
    Moves l (fun i => Ward.clock (Z i) (Y i)) (Ward.clock z y) := by
  unfold Ward.clock
  apply moves_sum
  intro α
  have h := moves_adjoint hz hy 3 (Fin.castAdd 2 α) (Cells.tile standard)
  have g := moves_left hz hy α 11
  exact (h.mul g).add (g.mul h)

end ChargeLimit.Screen
