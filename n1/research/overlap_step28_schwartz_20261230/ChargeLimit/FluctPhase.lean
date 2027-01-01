import ChargeLimit.FluctSmooth

/-! Global coercivity and cutoff positivity for the classical translated action on the full tree Haar slice. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

lemma translated (F G : Links (Free N)) :
    Gibbs.distSq (G * F) G = Gibbs.distSq F 1 := by
  apply Finset.sum_congr rfl
  intro e _
  change ‖(G e).val * (F e).val - (G e).val‖^2 = chord (F e)^2
  rw [Laplace.move]

lemma phase (h : linkSq chord V < T.radius) : Nonempty (Phase (energy V)) := by
  refine ⟨⟨energy_cont V,(smooth V).contDiffAt,4*T.constant,mul_pos (by norm_num) T.constant_pos,?_⟩⟩
  intro F
  have hp := T.classical_gap h (TreeHaar.product V (center V * F))
  rw [(TreeHaar.fixed _ _).reduce_eq,← identify T h,Gibbs.exact_distance,translated,Tree.wilson] at hp
  rw [Asymptotic.increment,origin,energy,Laplace.action]
  linarith only [hp]

lemma support (h : linkSq chord V < T.radius) : 0 < amplitude c V 1 := by
  rw [amplitude,mul_one,Laplace.prefactor,identify T h,Control.point,Laplace.weight_eq 0 L.valid,
    zero_mul,Real.exp_zero,one_mul]
  exact Finset.prod_pos fun p _ =>
    L.positive L.zero_le (L.lift_le (classical L).hs (T.input h)) p

def coefficient (c : SU2 → ℝ) (V : GaugeField N) :=
  amplitude c V 1 * gaussianMass (energy V)

lemma coefficient_pos (h : linkSq chord V < T.radius) : 0 < coefficient c V :=
  mul_pos (support T h) (phase T h).some.integral_pos

end ChargeLimit.Fluctuation
