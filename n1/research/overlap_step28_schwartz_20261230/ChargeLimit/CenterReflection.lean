import ChargeLimit.EuclideanPair
import ChargeLimit.AdvanceCut

/-! Recenter the two probes at half the gap at finite cutoff.
After this change the reflected four-field word is an ordinary
adjoint times a word of length two. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Tubes
open Physical Ordered

lemma centered_reflect (a : ℝ) (f : Test) :
    advance (-a) (advance (2*a) (reflect f)) = reflect (advance (-a) f) := by
  ext x
  rw [advance_apply,advance_apply,reflect_apply,reflect_apply,advance_apply]
  congr 2
  ext μ
  cases μ using Fin.lastCases with
  | last =>
    change theta _ 3 = (_ : X) 3
    simp only [theta_time,PiLp.sub_apply,tick_time]
    ring
  | cast i => simp only [theta_space,PiLp.sub_apply,tick_space,sub_zero]

lemma centered_test {f : Test} (hf : HasCompactSupport (⇑f)) (a : ℝ) (n : ℕ) :
    waveTest n (advance_compact (-a) (advance_compact (2*a) (reflect_compact hf))) =
      mirror (waveTest n (advance_compact (-a) hf)) := by
  rw [← waveTest_reflect]
  have congr_test {u v : Test} (hu : HasCompactSupport (⇑u)) (hv : HasCompactSupport (⇑v))
      (e : u = v) : waveTest n hu = waveTest n hv := by subst v; rfl
  exact congr_test _ _ (centered_reflect a f)

end ChargeLimit.Tubes
namespace ChargeLimit.Ordered
open Physical Tubes
variable {D : Data} {f g : Test}

def twoWord (f g : Test) : Word := [(.bilinear false,f),(.bilinear true,g)]

def squareWord (f g : Test) : Word :=
  [(.bilinear false,mirror g),(.bilinear true,mirror f),(.bilinear false,f),(.bilinear true,g)]

lemma cut_pair (h : PairOrder f g) (n : ℕ) :
    cutWord pairLabels h.compact2 n = twoWord (waveTest n h.left) (waveTest n h.right) := by
  simp only [cutWord,tuple,List.ofFn_succ,List.ofFn_zero]
  rfl

lemma WightmanData.center_pair (p : WightmanData D) (h : PairOrder f g) (a : ℝ) (n : ℕ) :
    D.moment (cutWord pairLabels h.compact2 n) =
      D.moment (twoWord (waveTest n (advance_compact (-a) h.left))
        (waveTest n (advance_compact (-a) h.right))) := by
  rw [← p.cut_advance pairLabels h.compact2 n (-a)]
  simp only [cutWord,tuple,List.ofFn_succ,List.ofFn_zero]
  rfl

lemma WightmanData.center_square (p : WightmanData D) (h : PairOrder f g) (a : ℝ) (n : ℕ) :
    D.moment (cutWord squareLabels (h.compact4 (2*a)) n) =
      D.moment (squareWord (waveTest n (advance_compact (-a) h.left))
        (waveTest n (advance_compact (-a) h.right))) := by
  rw [← p.cut_advance squareLabels (h.compact4 (2*a)) n (-a)]
  unfold squareWord
  rw [← centered_test h.right,← centered_test h.left]
  simp only [cutWord,tuple,List.ofFn_succ,List.ofFn_zero]
  rfl

end ChargeLimit.Ordered
