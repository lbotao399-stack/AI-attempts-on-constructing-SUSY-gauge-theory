import PatchGap.Solve
import PatchGap.Conjugate
import PatchGap.Weak

/-! Frame coordinates use the original group exponential. The pair input is the displacement of the order-averaged matrix from the identity. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

abbrev Pairs (S : Type) := S → S → Mat2
abbrev Slice (S : Type) := S → Fin 3 → ℝ

def dressed (M : Pairs S) (h : S → SU2) (x y : S) :=
  wrap (h x) (h y) (1+M x y)

def eqn (r : S) (p : Pairs S × Slice S) : Slice S :=
  fun x c => p.2 r c + (∑ y,
    (coord c (dressed p.1 (HeldChart.link ∘ p.2) x y) -
     coord c (dressed p.1 (HeldChart.link ∘ p.2) r y))) / (Fintype.card S:ℝ)

def forcing (r : S) (M : Pairs S) : Slice S :=
  fun x c => (∑ y, (coord c (M x y) - coord c (M r y))) / (Fintype.card S:ℝ)

omit [Fintype S] in
theorem at_flat (x y : S) : dressed 0 (fun _ => 1) x y = 1 := by
  simp [dressed,wrap,fund_one]

theorem origin_eqn (r : S) : eqn r 0 = 0 := by
  funext x c
  simp [eqn,dressed,wrap,HeldChart.link_zero,fund_one]

theorem link_analytic :
    ContDiff ℝ ω (fun x => fundamental (HeldChart.link x)) := by
  have h : ContDiff ℝ ω (exp : Mat2 → Mat2) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact h.comp HeldChart.lie.contDiff

theorem analytic_dressed (x y : S) : ContDiff ℝ ω
    (fun p : Pairs S × Slice S => dressed p.1 (HeldChart.link ∘ p.2) x y) := by
  have l (a : S) : ContDiff ℝ ω
      (fun p : Pairs S × Slice S => fundamental (HeldChart.link (p.2 a))) :=
    link_analytic.comp ((contDiff_apply ℝ _ a).comp contDiff_snd)
  have h : ContDiff ℝ ω (fun p : Pairs S × Slice S => p.1 x y) :=
    (contDiff_apply ℝ _ y).comp ((contDiff_apply ℝ _ x).comp contDiff_fst)
  exact ((l x).mul (contDiff_const.add h)).mul (adj.contDiff.comp (l y))

theorem analytic_eqn (r : S) : ContDiff ℝ ω (eqn r) := by
  refine contDiff_pi.mpr fun x => contDiff_pi.mpr fun c => ?_
  have a : ContDiff ℝ ω (fun p : Pairs S × Slice S => p.2 r c) :=
    (contDiff_apply ℝ _ c).comp ((contDiff_apply ℝ _ r).comp contDiff_snd)
  exact a.add ((ContDiff.sum fun y _ =>
    ((coord c).contDiff.comp (analytic_dressed x y)).sub
    ((coord c).contDiff.comp (analytic_dressed r y))).div_const _)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Pairs
#print axioms XuGap.PatchGap.Slice
#print axioms XuGap.PatchGap.dressed
#print axioms XuGap.PatchGap.eqn
#print axioms XuGap.PatchGap.forcing
#print axioms XuGap.PatchGap.at_flat
#print axioms XuGap.PatchGap.origin_eqn
#print axioms XuGap.PatchGap.link_analytic
#print axioms XuGap.PatchGap.analytic_dressed
#print axioms XuGap.PatchGap.analytic_eqn
