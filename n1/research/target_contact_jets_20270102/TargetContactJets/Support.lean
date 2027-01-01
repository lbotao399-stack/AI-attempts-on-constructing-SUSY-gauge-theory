import TargetContactJets.Contact

/-! A contact is supported on the actual common diagonal. It acts by an ordinary integral on compact smooth joint tests. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
def anchor (n : ℕ) (y : Local n) : Chart 4 := positionBlock y 0

theorem anchor_project (n : ℕ) (x : Chart 4) : anchor n (together n x) = x := by
  ext μ
  simp [anchor,positionBlock,together]

theorem anchor_continuous (n : ℕ) : Continuous (anchor n) :=
  continuous_pi fun _ => continuous_apply _

theorem together_continuous (n : ℕ) : Continuous (together n) :=
  continuous_pi fun _ => continuous_apply _

theorem compact (u : Data d) (i : ι) (h : ℤ) {f : Local (d i) → ℂ}
    (s : HasCompactSupport f) : HasCompactSupport (sample u i h f) := by
  apply HasCompactSupport.intro ((show IsCompact (tsupport f) from s).image
    (anchor_continuous (d i)))
  intro x a
  exact local_zero u i h (fun e => a ⟨together (d i) x,e,anchor_project _ _⟩)

theorem sample_continuous (u : Data d) (i : ι) (h : ℤ) {f : Local (d i) → ℂ}
    (s : ContDiff ℝ ∞ f) : Continuous (sample u i h f) := by
  refine continuous_finsetSum _ (fun k _ => continuous_finsetSum _ fun a _ =>
    continuous_const.mul ?_)
  have g := (contDiff_infty.mp s k).continuous_iteratedFDeriv (m:=k) le_rfl
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Local (d i)) ℂ
    (fun j => unitAxis (liftIndex (a j)))).continuous.comp (g.comp (together_continuous _))

def diagonal (u : Data d) (i : ι) (h : ℤ) (f : Local (d i) → ℂ) :=
  ∫ x, sample u i h f x

theorem admissible (u : Data d) (i : ι) (h : ℤ) {f : Local (d i) → ℂ}
    (s : ContDiff ℝ ∞ f) (r : HasCompactSupport f) :
    Integrable (sample u i h f) :=
  (sample_continuous u i h s).integrable_of_hasCompactSupport (compact u i h r)

theorem away (u : Data d) (i : ι) (h : ℤ) {f : Local (d i) → ℂ}
    (w : ∀ x, together (d i) x ∉ tsupport f) : diagonal u i h f = 0 := by
  simp only [diagonal,fun x => local_zero u i h (w x),integral_zero]

end
end TargetContactJets

#print axioms TargetContactJets.anchor
#print axioms TargetContactJets.anchor_project
#print axioms TargetContactJets.anchor_continuous
#print axioms TargetContactJets.together_continuous
#print axioms TargetContactJets.compact
#print axioms TargetContactJets.sample_continuous
#print axioms TargetContactJets.diagonal
#print axioms TargetContactJets.admissible
#print axioms TargetContactJets.away
