import Su2Construction.Haar

/-! Concrete smooth rows. The hypotheses of the undivided Haar theorem
are automatic for smooth functions of the fundamental links and for the
actual clover, supercurrent, gluino and massive equation rows. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

variable {n : ℕ} (R : LinkRotation n) (U : Config n)

theorem smooth_test (F : (Link n → Mat2) → ℂ)
    (h : ContDiffAt ℝ 1 F (fun l => fundamental (U l))) :
    Along R.flow (fun V => F (fun l => fundamental (V l))) U := by
  have hw : Along R.flow (fun V l => fundamental (V l)) U :=
    along_pi (fun l => along_link R U l)
  exact hw.comp h

theorem uniform_test (c : Config n → ℂ) (hc : ∀ V, Along R.flow c V) :
    ∃ C : ℝ, ∀ V, ‖c V‖ ≤ C ∧ ‖velocity R.flow c V‖ ≤ C := by
  have h : Continuous c := continuous_iff_continuousAt.mpr fun V => (hc V).1
  have hd : Continuous (velocity R.flow c) :=
    continuous_iff_continuousAt.mpr fun V => (hc V).2.1
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image h.norm.continuousOn
  obtain ⟨N,hN⟩ := isCompact_univ.bddAbove_image hd.norm.continuousOn
  exact ⟨max M N,fun V => ⟨(hM ⟨V,Set.mem_univ _,rfl⟩).trans (le_max_left _ _),
    (hN ⟨V,Set.mem_univ _,rfl⟩).trans (le_max_right _ _)⟩⟩

variable [NeZero n]

theorem smooth_holonomy (x : Site n) (p : List Step) :
    Along R.flow (fun V => holonomy V x p) U := by
  induction p generalizing x with
  | nil => exact along_const _
  | cons s p ih =>
    have e : Along R.flow (fun V => edge V x s) U := by
      rcases s with ⟨μ,_|_⟩
      · exact (along_link R U _).adjoint
      · exact along_link R U _
    exact e.times (ih _)

theorem smooth_clover (x : Site n) (ρ σ : Fin 4) :
    Along R.flow (fun V => clover V x ρ σ) U := by
  have h (p : Fin 4) := smooth_holonomy R U x (cloverLeaves ρ σ p)
  exact (along_sum Finset.univ (fun p V => holonomy V x (cloverLeaves ρ σ p) -
    star (holonomy V x (cloverLeaves ρ σ p))) (fun p => (h p).sub (h p).adjoint)).scale _

theorem smooth_spin (x : Site n) (a : Fin 3) :
    Along R.flow (fun V => curvatureSpin V x a) U := by
  have hc (ρ σ : Fin 4) : Along R.flow (fun V => (curvatureCoord V x ρ σ a : ℂ)) U :=
    ((along_const (-2:ℝ)).times
      ((along_const (physicalGenerator a)).times (smooth_clover R U x ρ σ)).trace).toComplex
  have h (ρ σ : Fin 4) : Along R.flow
      (fun V => (curvatureCoord V x ρ σ a : ℂ) • gammaBivector ρ σ) U := by
    apply along_matrix
    intro i j
    exact (hc ρ σ).times (along_const (gammaBivector ρ σ i j))
  exact (along_sum Finset.univ (fun ρ V => ∑ σ, (curvatureCoord V x ρ σ a : ℂ) •
    gammaBivector ρ σ) (fun ρ => along_sum Finset.univ
      (fun σ V => (curvatureCoord V x ρ σ a : ℂ) • gammaBivector ρ σ) (h ρ))).scale _

theorem smooth_currents (x : Site n) (μ α : Fin 4) (i : Slot n) :
    Along R.flow (fun V => supercurrentRow V x μ α i) U ∧
    Along R.flow (fun V => curvatureTraceRow V x α i) U := by
  by_cases h : i.1 = x
  · simp only [supercurrentRow,curvatureTraceRow,if_pos h]
    have hs := smooth_spin R U x i.2.2
    exact ⟨(hs.times (along_const (gammaSpin μ))).entry _ _,hs.entry _ _⟩
  · simp only [supercurrentRow,curvatureTraceRow,if_neg h]
    exact ⟨along_const _,along_const _⟩

theorem smooth_equation (a m : ℝ) (g : Config n → Slot n → ℂ)
    (hg : ∀ i, Along R.flow (fun V => g V i) U) (h : ‖slack (wilsonH U)‖ < 1)
    (i : Slot n) :
    Along R.flow (fun V => smearedGluinoRow a (g V) i) U ∧
    Along R.flow (fun V => equationRow a m V (g V) i) U := by
  have hm : Along R.flow (fun V => massive V m) U :=
    (along_const _).plus ((along_dirac R U h).scale _)
  exact ⟨(along_const _).times (hg i), (along_const _).times
    (along_sum Finset.univ (fun j V => g V j * massive V m j i)
      (fun j => (hg j).times (hm.entry j i)))⟩

end XuGap.Su2Construction
end
