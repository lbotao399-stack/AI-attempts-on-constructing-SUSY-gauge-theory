import ChargeLimit.ScreenJetAlgebra

/-! Smoothness of the actual Dirac path and local identification of its real logarithm. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N}

open Thermal.Vacuum

def path (cut : Lattice N) (A : Tree.Links N) (t : ℝ) :=
  overlap cut (Tree.lift A t)

lemma regular (A : Tree.Links N) : ∀ᶠ t in 𝓝 (0:ℝ), Regular (Tree.lift A t) := by
  obtain ⟨D⟩ := ComplexLink.exists_domain
  have he : ContinuousAt (fun t : ℝ => ComplexLink.length A * |t|) 0 := by fun_prop
  filter_upwards [he.eventually (gt_mem_nhds (a:=D.radius) (by simpa using D.pos))] with t ht
  exact D.real A t ht

lemma smooth (cut : Lattice N) (A : Tree.Links N) :
    ContDiffAt ℝ 2 (path cut A) 0 ∧
    ContDiffAt ℝ 2 (fun t => logPf cut (Tree.lift A t)) 0 := by
  have h : ContDiff ℝ 2 (fun t => Laplace.point (Tree.lift A t)) :=
    contDiff_pi.mpr (Thermal.Model.lifted A)
  have hc := (Tree.lifted A).cold
  constructor
  · have hd := dirac_smooth cut (V:=1) trivial_regular 2
    rw [← hc] at hd
    apply (hd.comp 0 h.contDiffAt).congr_of_eventuallyEq
    filter_upwards [regular A] with t ht
    exact (dirac_value cut ht).symm
  · have hd := regularity cut 2
    rw [← hc] at hd
    apply (hd.comp 0 h.contDiffAt).congr_of_eventuallyEq
    filter_upwards [regular A] with t ht
    simp only [Function.comp_apply,potential,logPf,factor_value cut ht]

end ChargeLimit.Screening
