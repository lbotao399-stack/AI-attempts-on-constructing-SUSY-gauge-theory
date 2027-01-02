import GroupedPaths.WordMatrices

/-! The full physical word and its absolute sum over the exterior basis use a single field. No truncation, missing target count or output dimension occurs in the bounds. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualWickTablePolynomial851 ActualWickGeneratedBase851 ActualGeneratedPathRow851
open ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
variable {Ω K Out : Type} {α : ℝ} {n : ℕ} [Fintype K] [Fintype Out] [LinearOrder Out]
    (A : Paths Ω α K Out) (C : Paths Ω α K K) (key : Fin n ↪ K)

variable {s b r h : ℝ} (ha : 0 ≤ α) (x : Ω)
    (o : A.cap s) (p : C.cap b) (hr : 0 < r) (budget : s + b / (r*h^2) ≤ r)

include ha o p hr budget in
theorem word_hasSum (out : Finset Out) :
    HasSum (generatedActualPayload (keyOpen A key x) (keyPair C key x) (keyTarget A key) h out)
      (wordRead (A.read x) (C.read x) key h out) := by
  rw [← word_eq A C key ha]
  exact complete_hasSum (keyOpen A key x) (keyPair C key x) (keyTarget A key) h
    (fun i => (A.bundle (key i)).weighted ha x)
    (fun i j => (C.get (key i) (key j)).weighted ha x) (word_rows A C key o p) hr budget out

include ha o p hr budget in
theorem word_norm :
    (∑ out : Finset Out, ‖wordRead (A.read x) (C.read x) key h out‖) ≤ r^n := by
  simp_rw [← word_eq A C key ha]
  exact complete_norm (keyOpen A key x) (keyPair C key x) (keyTarget A key) h
    (fun i => (A.bundle (key i)).weighted ha x)
    (fun i j => (C.get (key i) (key j)).weighted ha x) (word_rows A C key o p) hr budget

include ha o p hr budget in
theorem word_weighted (hh : 0 < h) :
    (∑ out : Finset Out, h^out.card * ‖wordUnscaled (A.read x) (C.read x) key out‖) ≤
      (h*r)^n := by
  simp_rw [← word_unscaled_eq A C key ha]
  exact weighted_norm (keyOpen A key x) (keyPair C key x) (keyTarget A key) h
    (fun i => (A.bundle (key i)).weighted ha x)
    (fun i j => (C.get (key i) (key j)).weighted ha x) (word_rows A C key o p) hr budget hh

include ha o p in
theorem word_root (hs : 0 ≤ s) (hb : 0 < b) (hh : 0 < h) :
    (∑ out : Finset Out, ‖wordRead (A.read x) (C.read x) key h out‖) ≤
      ((s + Real.sqrt (s^2 + 4*b/h^2))/2)^n :=
  word_norm A C key ha x o p (root_pos hs hb hh) (root_budget hs hb hh).le

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.word_hasSum
#print axioms XuGap.GroupedPaths.word_norm
#print axioms XuGap.GroupedPaths.word_weighted
#print axioms XuGap.GroupedPaths.word_root
