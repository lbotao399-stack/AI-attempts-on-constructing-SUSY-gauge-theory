import VirUnitary

/-!
# A single holomorphic orbit on the entire vertical strip
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {F : ι → ℂ → H}
variable {W : ℝ → H →L[ℂ] H}

theorem translate (k : Curves r f) (a : Charts r f F) (m : Acts r f F W) (i : ι)
    {t : ℝ} (h : |t| < r/16) {z : ℂ} (u : ‖z‖ < r/16) :
    W t (F i z) = F i (line t + z) := by
  apply VirtualRotation.ext k
  intro j
  have e : conj (line t) = line (-t) := by simp [line]
  rw [inverse_pair k a m j h,← e,pair k a j i (by rwa [length]) u]

def orbit (W : ℝ → H →L[ℂ] H) (F : ℂ → H) (z : ℂ) : H := W (-z.im) (F z.re)

theorem patch (k : Curves r f) (a : Charts r f F) (m : Acts r f F W) (g : Group W)
    (i : ι) {t : ℝ} {z : ℂ} (h : |t-z.im| < r/16) (u : |z.re| < r/16) :
    orbit W (F i) z = W (-t) (F i (z + line t)) := by
  have y : ‖(z.re:ℂ)‖ < r/16 := by simpa using u
  have l : z + line t = line (t-z.im) + z.re := by
    apply Complex.ext <;> simp [line]
    ring
  rw [l,← translate k a m i h y,← ContinuousLinearMap.mul_apply,← g.add,
    show -t + (t-z.im) = -z.im by ring]
  rfl

theorem tube (k : Curves r f) (a : Charts r f F) (m : Acts r f F W) (g : Group W) (i : ι) :
    DifferentiableOn ℂ (orbit W (F i)) (Tube (r/32)) := by
  intro z hz
  change |z.re| < r/32 at hz
  have p := k.pos
  have v : z + line z.im = (z.re:ℂ) := by apply Complex.ext <;> simp [line]
  have j : z + line z.im ∈ ball (0:ℂ) (r/8) := by
    rw [v,mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    linarith
  have d : DifferentiableAt ℂ (fun y => F i (y + line z.im)) z :=
    ((a.hol i).differentiableAt (isOpen_ball.mem_nhds j)).comp z
      (differentiableAt_id.add_const _)
  apply DifferentiableAt.differentiableWithinAt
  apply (((W (-z.im)).differentiable _).comp z d).congr_of_eventuallyEq
  have y : Continuous (fun w : ℂ => |z.im - w.im|) := by fun_prop
  filter_upwards [(y.tendsto z).eventually (gt_mem_nhds (show |z.im-z.im| < r/16 by
      rw [sub_self,abs_zero];linarith)),(continuous_re.abs.tendsto z).eventually
        (gt_mem_nhds (show |z.re| < r/16 by linarith))] with w hw l
  exact patch k a m g i hw l

#print axioms VirtualRotation.translate
#print axioms VirtualRotation.orbit
#print axioms VirtualRotation.patch
#print axioms VirtualRotation.tube
end VirtualRotation
