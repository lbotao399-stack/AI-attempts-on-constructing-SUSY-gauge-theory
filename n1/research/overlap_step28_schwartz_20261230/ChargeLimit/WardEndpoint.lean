import ChargeLimit.WardDisk

/-! Continue a *zero equation* as a single scalar holomorphic
function. Only the discrete probes are needed. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
variable (C : Coefficients) (α : Fin 4) (l : Fin k → Paper.Field) (u : Input (k+1))

lemma disk_zero {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F disk)
    (hz : ∀ n : ℕ, F (node n) = 0) {z : ℂ} (h : ‖z‖ < 1) : F z = 0 := by
  have he : DifferentiableOn ℂ (fun _ : ℂ => (0:ℂ)) disk := differentiableOn_const _
  rw [← (disk_read hd h).eq,show (fun n => F (node n)) = (fun _ => 0) from funext hz]
  exact (disk_read he h).eq

def shiftedTerm (T : QuantumTheory) (l : Fin k → Paper.Field)
    (u : Input k) (j : Fin k) (μ : Fin 4) (m : ℕ) :=
  ∫ x, differentiated u j μ x * T.continued l (Paper.shifted (node m) x)

lemma response_endpoint (T : QuantumTheory) (m : ℕ) :
    diskResponse C α l u T m (endpoint (u.scale m)) =
      ∑ μ, ∑ b, C μ α b * shiftedTerm T (append l b) u (Fin.last k) μ m := by
  have hp : 0 < u.scale m := speed_pos (node_pos m) u.size.nonneg
  simp only [diskResponse,factor_end hp,mul_one]
  simp only [diskTerm,deform,Input.scale,
    path_end (node_pos m) u.size.nonneg,shiftedTerm]

theorem at_height (W : IsWightman T) (m : ℕ)
    (h : ∀ n, divergenceTest (sector T) (wickRows C) α l (u.probe m n) = 0) :
    (∑ μ, ∑ b, C μ α b * shiftedTerm T (append l b) u (Fin.last k) μ m) = 0 := by
  rw [← response_endpoint]
  apply disk_zero (response_holomorphic _ _ _ _ W m) _
    (endpoint_lt (speed_pos (node_pos m) u.size.nonneg))
  intro n
  rw [response_node,h n,mul_zero]

end ChargeLimit.LatticeWard
