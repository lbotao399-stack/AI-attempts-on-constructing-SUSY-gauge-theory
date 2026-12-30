import VirPair
import LapEnd

/-!
# Simultaneous imaginary shifts preserve every mixed Gram entry
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {F : ι → ℂ → H}

def line (t : ℝ) : ℂ := -(t:ℂ) * I

theorem length (t : ℝ) : ‖line t‖ = |t| := by simp [line]

theorem origin (k : Curves r f) (a : Charts r f F) (i : ι) : F i 0 = f i 0 := by
  simpa using a.axis i 0 (by rw [abs_zero];exact div_pos k.pos (by norm_num))

theorem imaginary (k : Curves r f) (a : Charts r f F) (i j : ι)
    {s t : ℝ} (u : |s| < r/16) (v : |t| < r/16) :
    ⟪F i (line s),F j (line t)⟫_ℂ = ⟪f i 0,F j (line (t-s))⟫_ℂ := by
  have h := pair k a i j (z := line (-s)) (w := line t)
    (by simpa only [length,abs_neg] using u) (by simpa only [length] using v)
  have c : conj (line (-s)) = line s := by simp [line]
  have e : line (-s) + line t = line (t-s) := by simp only [line,ofReal_neg,ofReal_sub];ring
  rw [c,e] at h
  exact h

theorem gram (k : Curves r f) (a : Charts r f F) {t : ℝ} (v : |t| < r/16)
    (i j : ι) : ⟪F i (line t),F j (line t)⟫_ℂ = ⟪f i 0,f j 0⟫_ℂ := by
  rw [imaginary k a i j v v,sub_self,show line 0 = 0 by simp [line],origin k a]

theorem charts [CompleteSpace H] (k : Curves r f) : ∃ F, Charts r f F := by
  choose F d e using fun i => chart k.pos (show Hankel r (f i) from k.pair i i) (k.regular i)
  exact ⟨F,d,e⟩

#print axioms VirtualRotation.line
#print axioms VirtualRotation.length
#print axioms VirtualRotation.origin
#print axioms VirtualRotation.imaginary
#print axioms VirtualRotation.gram
#print axioms VirtualRotation.charts
end VirtualRotation
