import LoCharacterClaim
import LoRadii

/-!
# Real scalar information contained in an analytic word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzRaw
namespace LorentzScalar
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {v w : W}

theorem smooth_diagonals (f : Functional P K) (h : Small P w) : Twice P w := by
  obtain ⟨i,r,p,V,d,e⟩ := h
  have a : AnalyticAt ℝ V 0 :=
    (d.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self p)).restrictScalars
  let L := (innerSL ℂ (P.val w)).restrictScalars ℝ
  have b := (Complex.reCLM.analyticAt _).comp ((L.analyticAt _).comp a)
  have l : AnalyticAt ℝ it 0 :=
    (Complex.ofRealCLM.analyticAt (0:ℝ)).neg.mul analyticAt_const
  constructor
  · apply (b.comp_of_eq (Complex.ofRealCLM.analyticAt (0:ℝ)) (by simp)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with s hs
    have j := e s (by simpa [Metric.mem_ball,Real.dist_eq] using hs)
    change (P.kernel (P.mirror w) (P.turn s w)).re = (⟪P.val w,V s⟫_ℂ).re
    rw [j.2.1,f.pair _ _ i j.1]
  · apply (b.comp_of_eq l (by simp [it])).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with s hs
    have j := e s (by simpa [Metric.mem_ball,Real.dist_eq] using hs)
    change (⟪P.val w,T.U.lor (boost s) (P.val w)⟫_ℂ).re =
      (⟪P.val w,V (-(s:ℂ) * Complex.I)⟫_ℂ).re
    rw [j.2.2]

theorem match_test (f : Functional P K) (k : Positive P v) (h : Small P w) :
    Match P v w := by
  obtain ⟨_,r,p,V,d,e⟩ := h
  have u (s : ℝ) (j : |s| < r) : V (it s) = T.U.lor (boost s) (P.val w) := (e _ j).2.2
  obtain ⟨a,b⟩ := LorentzReflect.axes p d u
  have q := hasDerivAt_const (0:ℝ) (P.val v)
  have z := (HasDerivAt.inner ℂ q a).sub ((HasDerivAt.inner ℂ q b).const_mul Complex.I)
  rw [inner_zero_left,add_zero,inner_zero_left,add_zero,inner_smul_right,← mul_assoc,
    mul_neg,Complex.I_mul_I,neg_neg,one_mul,sub_self] at z
  apply z.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with s hs
  have j := e s (by simpa [Metric.mem_ball,Real.dist_eq] using hs)
  rw [j.2.1,f.pair _ _ k j.1]

#print axioms LorentzScalar.smooth_diagonals
#print axioms LorentzScalar.match_test
end LorentzScalar
