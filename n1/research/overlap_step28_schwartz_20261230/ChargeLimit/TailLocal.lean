import ChargeLimit.TailEntry
import ChargeLimit.TailVelocity
import ChargeLimit.TailStrict
import ChargeLimit.EquationDensity

/-! An entry of the differentiated overlap has a geometric tail
whenever the row's ball misses either endpoint, or cannot see the column. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

def cost (a : Fin 3) := 65552 * (2 * speed a)

lemma cost_nonneg (a : Fin 3) : 0 ≤ cost a := by
  have := speed_nonneg a
  unfold cost
  positivity

def path (r : Bool) (e : Edge N) (a : Fin 3) (V : GaugeField N) :=
  ∀ᶠ t in 𝓝 (0:ℝ), Regular (Equation.turn r e a t V)

theorem bound (cut : Lattice N) (h : path r e a V) (p q : Component N)
    (k : ℕ) (he : ∀ t, approxP (hermitianWilson cut (Equation.turn r e a t V)) k p q =
      approxP (hermitianWilson cut V) k p q) :
    ‖Equation.dirac r cut V e a p q‖ ≤ cost a * rate^k := by
  let H := fun t => hermitianWilson cut (Equation.turn r e a t V)
  have hd : HasDerivAt H (Equation.velocity r cut V e a) 0 := Equation.velocity_deriv _ _ _ _ _
  have hk : H 0 = hermitianWilson cut V := by simp [H]
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), Safe (H t) := h.mono fun _ ht => safe cut ht
  have w := entry k p q hd hs (Eventually.of_forall (fun t => by rw [hk]; exact he t))
  rw [hk] at w
  rw [Equation.dirac,chirality_mul]
  have hr := rate_pos
  exact w.trans ((mul_le_mul_of_nonneg_left (velocity r cut V e a) (by positivity)).trans
    (le_of_eq (by rw [cost]; ring)))

theorem local_bound (cut : Lattice N) (h : path r e a V) (p q : Component N)
    {k : ℕ} (hf : k = 0 ∨ ¬near p.1 k e ∨ 1+k*2 < distance p.1 q.1) :
    ‖Equation.dirac r cut V e a p q‖ ≤ cost a * rate^k := by
  apply bound cut h p q k
  intro t
  rcases hf with rfl|hl|hl
  · simp [approxP,rsApprox]
  · exact poly_fixed _ _ _ _ _ _ _ _ hl
  rw [← hermitian_is,← hermitian_is]
  have he := YM.CF.Lat.approximateLocal adjointHom cut k
  exact (he.stops _ p q hl).trans (he.stops _ p q hl).symm

end ChargeLimit.Tail
