import ChargeLimit.Periodic.Curl

/-! One power of momentum in every term of the first variation of the Wilson Hessian, including the ordered term. -/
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

lemma rotated_le (c : Root) (i : Fin 4) (u w : Space) (b d e : Fin 4) :
    ‖rotated (charge c) i 1 u w b d e‖ ≤ 32 := by
  rw [rotated,norm_mul,norm_mul,Complex.norm_I,mul_one]
  have ha (k : Fin 4) :
      ‖leg 1 u b d e k * transport i 1 w d e k‖ ≤ 4 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (leg_norm ..)).trans (transport_norm_le ..)
  exact (mul_le_mul (charge_norm c) (Probe.four ha) (norm_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

lemma alternator_le (v u : Space) (a b d e : Fin 4) :
    ‖alternator 1 v u a b d e‖ ≤ 16 := by
  have hh (p q : Fin 4) : ‖star (leg 1 v a d e p) * leg 1 u b d e q * order p q‖ ≤ 1 := by
    rw [norm_mul,norm_mul,norm_star]
    exact mul_le_one₀ (mul_le_one₀ (leg_norm ..) (norm_nonneg _) (leg_norm ..))
      (norm_nonneg _) (order_norm ..)
  exact (Probe.four (fun p => Probe.four (hh p))).trans_eq (by norm_num)

lemma vertex_le (h : ℝ) (he : z 1 v = z 1 (u+w)) (hw : ∀ k, |w k| ≤ mesh N)
    (c : Root) (i a b d e : Fin 4) :
    ‖vertex (charge c) i 1 u w a b d e‖ ≤
      64 * weight h v + 64 * weight h u + 32 * mesh N := by
  have ht (k : Fin 4) := (linear_diff w k).trans (hw k)
  have h₁ := mul_le_mul (outgoing h he a d e) (rotated_le c i u w b d e) (norm_nonneg _)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans (diff_le h v d)))
  have h₂ := mul_le_mul (rotated_le c i (u+w) (-w) a d e) (incoming h u b d e)
    (norm_nonneg _) (by norm_num)
  have hc : ‖(charge c:ℂ) * Complex.I / 2‖ ≤ 1 := by
    rw [norm_div,norm_mul,Complex.norm_I,mul_one]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num,div_le_one (by norm_num : (0:ℝ) < 2)]
    exact charge_norm c
  have h₃ := mul_le_mul (mul_le_mul hc (curl_le ht i d e) (norm_nonneg _) zero_le_one)
    (alternator_le (u+w) u a b d e) (norm_nonneg _)
    (by have := mesh_pos N; positivity)
  rw [vertex]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul,norm_star]
    exact h₁.trans_eq (by ring)
  · rw [norm_mul,norm_star]
    exact h₂.trans_eq (by ring)
  · rw [norm_mul,norm_mul _ (curl ..)]
    exact h₃.trans_eq (by ring)

end ChargeLimit.VectorLoop.WindowBound
