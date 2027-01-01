import ChargeLimit.ParityValue
import ChargeLimit.ParityUniform
import ChargeLimit.CubicPinch

/-! Comparison of both variational problems on the fixed colour subspace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}

open Chart.Bounds.Modulus (opt_bound)

lemma TileBound.pinch (m : TileBound M) (P : Bounds.Modulus L)
    (ho : Polarized A) (ha : ‖A‖ ≤ L.margin) (hr : r ≤ P.width)
    (hh : stretch L * ‖A‖ ≤ r) (hf : r ≤ 1) :
    |L.reduced 0 A - Tree.effective A / 4| ≤
      12*M*r^2 * (Bounds.Modulus.budget L * Forest.mass A) := by
  have hx := (L.lift_small L.zero_le ha).trans hh
  have hy : ‖Chart.encode (Forest.optimum N A)‖ ≤ r := (extension_bound L A).trans hh
  have hs : |(0:ℝ)| ≤ r := by rw [abs_zero]; exact (norm_nonneg _).trans hx
  have hp : 0 ≤ 12*M*r^2 := by have := m.pos; positivity
  have h1 := (m.value L (ho.lift L ha).reversed hx hf).trans
    (mul_le_mul_of_nonneg_left (P.size hr hs ha hx) hp)
  have h2 := (m.value L (X:=Chart.encode (Forest.optimum N A)) (ho.extension L).reversed hy hf).trans
    (mul_le_mul_of_nonneg_left (opt_bound L A) hp)
  rw [Chart.links_encode,Forest.optimum_energy] at h2
  have hl := Tree.least (L.fiber L.zero_le ha).down
  have ht := L.least L.zero_le ha (hy.trans (P.within hr)) (Chart.optimum_mem A)
  rw [Bounds.reduced,abs_le]
  constructor
  · linarith only [(abs_le.mp h1).1,hl]
  · linarith only [(abs_le.mp h2).2,ht,Chart.nonneg (Chart.encode (Forest.optimum N A) - L.lift 0 A)]

theorem quartic_section (L : Bounds c) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ {N : ℕ+} {A : Tree.Links N},
      Polarized A → ‖A‖ ≤ a →
      |L.reduced 0 A - Tree.effective A / 4| ≤ C * ‖A‖^2 * Forest.mass A := by
  obtain ⟨M,m⟩ := tile_bound
  obtain ⟨P⟩ := L.modulus
  have hm := m.pos
  have hs := stretch_pos L
  have hu : 0 < min P.width 1 := lt_min P.width_pos one_pos
  have hp : 0 < Bounds.Modulus.budget L := Bounds.Modulus.budget_pos
  refine ⟨min L.margin (min P.width 1/stretch L),12*M*stretch L^2 * Bounds.Modulus.budget L,
    lt_min L.margin_pos (by positivity),by positivity,?_⟩
  intro N A ho ha
  obtain ⟨hc,hd⟩ := le_min_iff.mp ha
  obtain ⟨hw,hf⟩ := le_min_iff.mp ((le_div_iff₀' hs).mp hd)
  exact (m.pinch P ho hc hw le_rfl hf).trans_eq (by ring)

end ChargeLimit.BoxLaw
