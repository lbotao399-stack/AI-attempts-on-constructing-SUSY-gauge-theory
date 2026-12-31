import MassBridge.Schedule

/-! The original Haar expectation of contact-ordered and exactly centered fields forms a separately linear array. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
open XuGap.CommonOS
variable {f g : Fin k → Test}

def readings (R : Renormalization tr) : ArrayOf Label :=
  fun i N _ V f => corrAO R i N (BoundsSplit.word V f)

theorem field_test_add (R : Renormalization tr) (i N : ℕ) (V : Label) (f g : Test) :
    fieldAO R i N V (f+g) = fieldAO R i N V f + fieldAO R i N V g := by
  have t := (mean_linear_on R i N V).map_add f g
  funext U
  simp only [fieldAO, t, smear_add_right, Pi.add_apply, map_add]
  abel

theorem field_test_mul (R : Renormalization tr) (i N : ℕ) (V : Label) (c : ℂ) (f : Test) :
    fieldAO R i N V (c • f) = c • fieldAO R i N V f := by
  have t := (mean_linear_on R i N V).map_smul c f
  rw [smul_eq_mul] at t
  funext U
  simp only [fieldAO, t, map_mul, smear_smul_right, Pi.smul_apply, map_smul, smul_sub]
  rw [← Algebra.smul_def]

theorem replace_test (R : Renormalization tr) (i N : ℕ) (V : Fin k → Label)
    (f : Tests k) (a : Fin k) (x : Test) :
    (fun j => fieldAO R i N (V j) (update f a x j)) =
      update (fun j => fieldAO R i N (V j) (f j)) a (fieldAO R i N (V a) x) := by
  funext j
  by_cases e : j = a
  · subst e; simp
  · simp [update_of_ne e]

theorem readings_add (R : Renormalization tr) (i N : ℕ) (V : Fin k → Label) (f : Tests k)
    (a : Fin k) (x y : Test) :
    readings R i N k V (update f a (x+y)) =
      readings R i N k V (update f a x) + readings R i N k V (update f a y) := by
  simp only [readings,BoundsSplit.word,corrAO_ev,replace_test,field_test_add]
  exact ev_add i N _ (fun j => good_fieldAO R i N _ _) a
    (good_fieldAO R i N _ _) (good_fieldAO R i N _ _)

theorem readings_separate (R : Renormalization tr) : Separate (readings R) := by
  refine ⟨fun i N _ f => ⟨fun V j v w => corrAO_add R i N V f j v w,
    fun V j c v => corrAO_smul R i N V f j c v⟩,?_⟩
  intro i N k V f j g
  have t := readings_add R i N V f j (f j - g) g
  rw [sub_add_cancel,update_eq_self] at t
  exact sub_eq_of_eq_add t

theorem readings_scale (R : Renormalization tr) (i N : ℕ) (V : Fin k → Label)
    (c : Fin k → ℂ) (g : Fin k → Test) :
    readings R i N k V (fun j => c j • g j) = (∏ j, c j) * readings R i N k V g := by
  simp only [readings,BoundsSplit.word,corrAO_ev,field_test_mul,ev]
  rw [MultilinearMap.map_smul_univ,expect_smul]

#print axioms MassBridge.readings
#print axioms MassBridge.field_test_add
#print axioms MassBridge.field_test_mul
#print axioms MassBridge.replace_test
#print axioms MassBridge.readings_add
#print axioms MassBridge.readings_separate
#print axioms MassBridge.readings_scale

end MassBridge
end
