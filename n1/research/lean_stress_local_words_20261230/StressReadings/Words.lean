import StressReadings.Boundary

/-! Read any compact Wightman word at the original selection. Handle the empty word separately. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
abbrev StringOf (T : Theory) := List (T.L × Test)

def labelsOf (T : Theory) (r : T.L → Label) (l : StringOf T) : Fin l.length → Label :=
  fun j => r (l.get j).1

def wordTest (T : Theory) (l : StringOf T) : Fin l.length → Test :=
  fun j => (l.get j).2

def value (T : Theory) (S : Schwinger) (r : T.L → Label) (l : StringOf T) (m : ℕ) : ℂ :=
  if 0 < l.length then boundary (sample S (labelsOf T r l)) (wordTest T l) (width m) else 1

theorem all_fields (T : Theory) (l : StringOf T) :
    List.ofFn (fun j => T.field (l.get j).1 (l.get j).2) =
      l.map (fun p => T.field p.1 p.2) := by
  have e := congrArg (List.map (fun p : T.L × Test => T.field p.1 p.2)) (List.ofFn_get l)
  rw [List.map_ofFn] at e
  exact e

theorem empty_vev {T : Theory} (hf : Fields T) : vev T [] = 1 := by
  simp [vev, inner_self_eq_norm_sq_to_K, hf.vacuum_norm]

theorem value_limit {P : Programme} (tie : P.Tie) (s : Selection P.R)
    (hf : Fields (P.limit s).T) {r : (P.limit s).T.L → Label}
    (hr : Function.RightInverse r (P.limit s).read) (l : StringOf (P.limit s).T)
    (hc : ∀ p ∈ l, HasCompactSupport p.2) :
    Tendsto (value (P.limit s).T s.S r l) atTop (𝓝 (vev (P.limit s).T l)) := by
  unfold value
  by_cases d : 0 < l.length
  · have h := (boundary_limit tie s (labelsOf _ r l) d (wordTest _ l)
      (fun j => hc _ (List.get_mem _ _))).comp narrow
    simp only [labelsOf, wordTest, hr _, all_fields] at h
    simpa only [vev, if_pos d, Function.comp_def] using h
  · have e : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos d)
    subst l
    rw [empty_vev hf]
    simp only [List.length_nil, lt_self_iff_false, if_false]
    exact tendsto_const_nhds

#print axioms StressReadings.StringOf
#print axioms StressReadings.labelsOf
#print axioms StressReadings.wordTest
#print axioms StressReadings.value
#print axioms StressReadings.all_fields
#print axioms StressReadings.empty_vev
#print axioms StressReadings.value_limit

end StressReadings
