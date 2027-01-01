import ChargeLimit.Periodic.Fourier

/-! Dimension-free bounds for the stored legs, the partial transport along a plaquette and the two harmonic coordinates. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
open FlatGauge (block Uop F B scale χ)
open FiniteDet (coeff signal)
variable {a₁ a₂ b₁ b₂ d e g k : Fin 4} {α β γ δ X Y U V Z : ℂ}

lemma charge_norm (c : Root) : ‖(charge c:ℂ)‖ ≤ 2 := by
  fin_cases c <;> norm_num [charge]

lemma inc_norm (i j : Fin 4) : ‖inc i j‖ ≤ 1 := by
  unfold inc
  split <;> simp

lemma leg_norm (u : Space) (a d e k : Fin 4) : ‖leg 1 u a d e k‖ ≤ 1 := by
  fin_cases k <;> simp [leg,link_norm,inc_norm]

lemma order_norm (i j : Fin 4) : ‖order i j‖ ≤ 1 := by
  unfold order
  split_ifs <;> simp

lemma transport_norm_le (u : Space) (i d e k : Fin 4) : ‖transport i 1 u d e k‖ ≤ 4 := by
  have h (a b : Fin 4) : ‖z 1 u a * inc b i‖ ≤ 1 := by
    rw [norm_mul,link_norm,one_mul]
    exact inc_norm _ _
  have h2 := (norm_add_le _ _).trans (add_le_add (inc_norm d i) (h d e))
  have h3 := (norm_sub_le _ _).trans (add_le_add h2 (h e d))
  have h4 := (norm_sub_le _ _).trans (add_le_add h3 (inc_norm e i))
  fin_cases k <;> simp [transport] <;> linarith [inc_norm d i]

lemma turn_norm (u : Space) (i d e k g : Fin 4) : ‖turn i 1 u d e k g‖ ≤ 8 :=
  ((norm_sub_le _ _).trans (add_le_add (transport_norm_le u i d e g)
    (transport_norm_le u i d e k))).trans_eq (by norm_num)

lemma direction_small (s : Bool) :
    ‖(RealWave.direction s).1‖ ≤ 1 ∧ ‖(RealWave.direction s).2‖ ≤ 1 := by
  cases s <;> norm_num [RealWave.direction,RealWave.cosine,RealWave.sine,RealWave.e₁,
    RealWave.e₂,Prod.smul_mk,norm_div]

end ChargeLimit.VectorLoop.WindowBound
