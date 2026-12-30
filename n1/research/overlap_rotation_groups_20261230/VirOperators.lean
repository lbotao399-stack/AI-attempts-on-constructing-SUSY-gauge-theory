import VirLocal
import VirGlobal

/-!
# The global extension is contractive in both directions and strongly continuous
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

structure Group (U : ℝ → H →L[ℂ] H) : Prop where
  zero : U 0 = 1
  add (s t : ℝ) : U (s+t) = U s * U t
  norm (t : ℝ) : ‖U t‖ ≤ 1
  strong (v : H) : Continuous (fun t => U t v)

theorem operators [CompleteSpace H] (k : Curves r f) (a : Charts r f F) :
    ∃ U : ℝ → H →L[ℂ] H, Group U ∧ Acts r f F U := by
  obtain ⟨W,m⟩ := family k a
  obtain ⟨U,⟨z,l,b⟩,_⟩ := globalize (law k a m)
  have p : 0 < r/16 := div_pos k.pos (by norm_num)
  have h (t : ℝ) : ‖U t‖ ≤ 1 := by
    obtain ⟨n,h₀,h₁⟩ := (small p t).exists
    rw [unique_step U z l t n h₀,b _ h₁]
    exact (norm_pow_le' _ h₀).trans (pow_le_one₀ (norm_nonneg _) (m _ h₁).1)
  have c : Acts r f F U := fun t q => by rw [b _ q];exact m _ q
  refine ⟨U,⟨z,l,h,?_⟩,c⟩
  apply OsReflection.strong (total k) U h
  intro i
  have eq : draw (fun j => f j 0) (OsReflection.atom i) = f i 0 :=
    sample (fun j => f j 0) i
  simp only [eq]
  apply continuous_iff_continuousAt.mpr
  intro x
  have w : ContinuousAt (fun t => line (t-x)) x := by unfold line;fun_prop
  have o : line (x-x) ∈ ball (0:ℂ) (r/8) := by
    rw [mem_ball_zero_iff,length,sub_self,abs_zero]
    linarith
  have g := ((a.hol i).continuousOn.continuousAt (isOpen_ball.mem_nhds o)).comp (f := fun t => line (t-x)) w
  apply ((U x).continuous.continuousAt.comp (f := fun t => F i (line (t-x))) g).congr
  filter_upwards [Metric.ball_mem_nhds x p] with t ht
  have u : |t-x| < r/16 := by simpa only [mem_ball,Real.dist_eq] using ht
  change U x (F i (line (t-x))) = U t (f i 0)
  rw [← (c _ u).2, ← ContinuousLinearMap.mul_apply, ← l,add_sub_cancel]

#print axioms VirtualRotation.Group
#print axioms VirtualRotation.operators
end VirtualRotation
