import VacuumShare.Control
import VacuumShare.Persistent

/-! The integrated test can hold when pointwise twist fails. Without it, even the positive limit of the energy can persist everywhere. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

def pointwise (X : Model) : Prop :=
  ∀ i, ∀ x ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP i N x).re ≤ (X.F i N x).re + ε

theorem slack :
    Frame (exampleRow 0) ∧ JointPoint (exampleRow 0) ∧ Scaled (exampleRow 0) ∧
      detected (sharePair (exampleRow 0)) ∧ ¬ pointwise (exampleRow 0) := by
  refine ⟨example_frame le_rfl,example_point le_rfl,example_sign le_rfl,?_,?_⟩
  · have w : coreWindow (sharePair (exampleRow 0)) = Icc (1:ℝ) 3 := by
      norm_num [coreWindow,exampleRow,sharePair]
    refine ⟨(3-1)*(1/(1+Real.exp 1)),by positivity,Eventually.of_forall fun i =>
      Eventually.of_forall fun N => ?_⟩
    rw [w]
    have e (x : ℝ) : 1 - (sharePair (exampleRow 0)).rat i N x = 1/(1+Real.exp 1) := by
      simpa [Model.rat,exampleRow,sharePair] using complement (Real.exp_pos 1).le
    simp_rw [e]
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc]
    norm_num
  · intro h
    obtain ⟨N,hN⟩ := (h 0 0 (by norm_num [exampleRow]) (1/2) (by norm_num)).exists
    rw [actual,Complex.ofReal_re] at hN
    simp only [exampleRow,zero_mul,add_zero,Complex.one_re] at hN
    linarith [Real.add_one_le_exp 1]

theorem persists {t : ℝ} (ht : 0 < t) (x : ℝ) (p c : ℕ → ℕ) (H r e : ℕ → ℝ)
    (w : ∀ n, (exampleRow t).At x (p n) c (H n) (r n) (e n)) :
    ¬ Tendsto e atTop (𝓝 0) := by
  intro te
  have a : 0 = 3 / (4 * Real.pi ^ 2) * (t*Real.exp (-x)) :=
    tendsto_nhds_unique te (tendsto_const_nhds.congr fun n => (row_limit (w n)).symm)
  exact (by positivity : 0 < 3 / (4 * Real.pi ^ 2) * (t*Real.exp (-x))).ne a

theorem invisible {t : ℝ} (ht : 0 < t) :
    Frame (exampleRow t) ∧ JointPoint (exampleRow t) ∧ Scaled (exampleRow t) ∧
      ¬ detected (sharePair (exampleRow t)) := by
  have g := example_frame ht.le
  have a := example_point ht.le
  have b := example_sign ht.le
  refine ⟨g,a,b,fun v => ?_⟩
  obtain ⟨x,_,_,p,c,H,r,e,_,_,w,h,_⟩ := choose_auxiliary g (auxiliary g a b) v
    (Q := fun _ => True) (ae_of_all _ fun _ => trivial)
  exact persists ht x p c H r e w h

end VacuumShare

#print axioms VacuumShare.slack
#print axioms VacuumShare.persists
#print axioms VacuumShare.invisible
