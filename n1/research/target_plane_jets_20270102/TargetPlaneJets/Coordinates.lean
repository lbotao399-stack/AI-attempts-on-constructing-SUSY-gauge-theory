import TargetPlaneJets.Plane

/-! Actual box displacements with slot zero anchored. Integer centers use precisely the Step 16 indexing. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint TargetEnclosingTest TargetGradedClusters
variable {n : ℕ} {V : Type*}
abbrev Local (n : ℕ) := Chart (4*(n+1))

def offset (i : Fin (4*n)) (x : Local n) :=
  positionBlock x (finProdFinEquiv.symm i).2.succ (finProdFinEquiv.symm i).1 -
  positionBlock x 0 (finProdFinEquiv.symm i).1

theorem offset_smooth (i : Fin (4*n)) : ContDiff ℝ ∞ (offset i) :=
  (contDiff_apply ℝ ℝ _).sub (contDiff_apply ℝ ℝ _)

def place (u : GoT.E4) (z : Index n) (x : Local n) : Momentum n :=
  fun j μ => arrangement u z j μ + positionBlock x j μ

theorem difference (u : GoT.E4) (z : Index n) (x : Local n) (μ : Fin 4) (j : Fin n) :
    shift offset (vector z) (finProdFinEquiv (μ,j)) x =
      place u z x j.succ μ - place u z x 0 μ := by
  simp [shift,offset,place,arrangement,translationCenter,vector]
  ring

def linearPhase (P X : Momentum n) : ℂ :=
  ∑ μ : Fin 4, ∑ j : Fin (n+1), (P j μ:ℂ) * (Complex.I * (X j μ:ℂ))

theorem component (p : Chart (4*n)) (X : Momentum n) (μ : Fin 4) :
    (∑ j : Fin (n+1), (insertOrigin p j μ:ℂ) * (Complex.I * (X j μ:ℂ))) =
    ∑ j : Fin n, ((positionBlock p j μ:ℝ):ℂ) * (Complex.I * ((X j.succ μ:ℂ)- X 0 μ)) := by
  simp only [Fin.sum_univ_succ,insert_zero,insert_succ,Complex.ofReal_neg,Complex.ofReal_sum,
    mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,neg_mul]
  ring

theorem exact_phase (u : GoT.E4) (z : Index n) (x : Local n) (p : Chart (4*n)) :
    exponent (shift offset (vector z)) p x =
    linearPhase (insertOrigin p) (place u z x) := by
  rw [linearPhase,exponent,← Equiv.sum_comp (finProdFinEquiv (m:=4) (n:=n)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [component]
  simp only [letter,difference u,Complex.ofReal_sub,positionBlock]

end
end TargetPlaneJets

#print axioms TargetPlaneJets.Local
#print axioms TargetPlaneJets.offset
#print axioms TargetPlaneJets.offset_smooth
#print axioms TargetPlaneJets.place
#print axioms TargetPlaneJets.difference
#print axioms TargetPlaneJets.linearPhase
#print axioms TargetPlaneJets.component
#print axioms TargetPlaneJets.exact_phase
