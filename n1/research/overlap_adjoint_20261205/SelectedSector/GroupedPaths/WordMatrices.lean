import GroupedPaths.WholeRow

/-! Bind the complete occurrence expansion to the numerical table on the original ordered physical word. The same key drives the open and pair rows. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualWickTablePolynomial851 ActualWickGeneratedBase851 ActualGeneratedPathRow851
open ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
variable {Ω K Out : Type} {α : ℝ} {n : ℕ} [Fintype K] [Fintype Out] [LinearOrder Out]
    (A : Paths Ω α K Out) (C : Paths Ω α K K) (key : Fin n ↪ K)

def keyTarget (i : Fin n) (p : (A.bundle (key i)).Path) : Out := p.1

def keyOpen (x : Ω) (i : Fin n) := (A.bundle (key i)).value x

def keyPair (x : Ω) (i j : Fin n) := (C.get (key i) (key j)).value x

def wordRead (op : Matrix K Out ℂ) (pr : Matrix K K ℂ) (key : Fin n ↪ K) (h : ℝ)
    (out : Finset Out) : ℂ :=
  actualTableRead (fun _ => (Finset.univ : Finset Out).toList)
    (fun i y => op (key i) y) (fun i j => pr (key i) (key j)/(h : ℂ)^2)
    (List.finRange n) out

def wordUnscaled (op : Matrix K Out ℂ) (pr : Matrix K K ℂ) (key : Fin n ↪ K)
    (out : Finset Out) : ℂ :=
  actualTableRead (fun _ => (Finset.univ : Finset Out).toList)
    (fun i y => op (key i) y) (fun i j => pr (key i) (key j))
    (List.finRange n) out

omit [Fintype K] in
theorem key_to_output (ha : 0 ≤ α) (x : Ω) (i : Fin n) (y : Out) :
    (∑' p, toOutput (keyOpen A key x) (keyTarget A key) i y p) = A.read x (key i) y :=
  A.at_output ha x (key i) y

omit [Fintype K] in
theorem word_eq (ha : 0 ≤ α) (x : Ω) (h : ℝ) (out : Finset Out) :
    completeRead (keyOpen A key x) (keyPair C key x) (keyTarget A key) h out =
      wordRead (A.read x) (C.read x) key h out := by
  simp only [completeRead, key_to_output A key ha x]
  rfl

omit [Fintype K] in
theorem word_unscaled_eq (ha : 0 ≤ α) (x : Ω) (out : Finset Out) :
    unscaledRead (keyOpen A key x) (keyPair C key x) (keyTarget A key) out =
      wordUnscaled (A.read x) (C.read x) key out := by
  simp only [unscaledRead, key_to_output A key ha x]
  rfl

variable {s b : ℝ}
omit [LinearOrder Out] in
theorem word_rows (o : A.cap s) (p : C.cap b) :
    Rows (fun i => (A.bundle (key i)).weight)
      (fun i j => (C.get (key i) (key j)).weight) s b := by
  constructor
  · intro i u
    exact ((A.bundle (key i)).partial_le u).trans ((A.bundle_total _).trans_le (o (key i)))
  · exact fun i u => (C.restricted key i u).trans (p (key i))

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.keyTarget
#print axioms XuGap.GroupedPaths.keyOpen
#print axioms XuGap.GroupedPaths.keyPair
#print axioms XuGap.GroupedPaths.wordRead
#print axioms XuGap.GroupedPaths.wordUnscaled
#print axioms XuGap.GroupedPaths.key_to_output
#print axioms XuGap.GroupedPaths.word_eq
#print axioms XuGap.GroupedPaths.word_unscaled_eq
#print axioms XuGap.GroupedPaths.word_rows
