import LapUniform
import LapRat
import LapMesh

/-!
# The factorial meshes determine an analytic vector on the whole interior disc
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {r : ℝ} {f : ℝ → H}

theorem interior (p : 0 < r) (h : Hankel r f) :
    ∃ G : ℂ → H, DifferentiableOn ℂ G (ball 0 (1/4)) ∧
      ∀ x : ℚ, |(x:ℝ)| < 1/4 → G ((x:ℝ):ℂ) = f ((x:ℝ)*(r/2)) := by
  choose F d b e using fun n => mesh p h n.factorial (Nat.factorial_pos n)
  have at_rat (x : ℚ) (q : |(x:ℝ)| < 1) :
      ∀ᶠ n in atTop, F n ((x:ℝ):ℂ) = f ((x:ℝ)*(r/2)) := by
    filter_upwards [contains x q] with n hn
    obtain ⟨k,v,y,t⟩ := hn
    exact e n _ k v y t
  let D : Set ℂ := (fun x : ℚ => ((x:ℝ):ℂ)) '' Ioo (-(1/8) : ℚ) (1/8)
  have i : D.Infinite := (Set.Ioo_infinite (by norm_num : -(1/8:ℚ)<1/8)).image
    (Complex.ofReal_injective.comp Rat.cast_injective).injOn
  have t (x : ℚ) (a : x ∈ Ioo (-(1/8) : ℚ) (1/8)) : |(x:ℝ)| < 1/8 := by
    have u : ((|x|:ℚ):ℝ) < ((1/8:ℚ):ℝ) := Rat.cast_lt.mpr (abs_lt.mpr a)
    push_cast at u
    exact u
  have s (z) (j : z ∈ D) : ‖z‖ ≤ 1/8 := by
    obtain ⟨x,l,rfl⟩ := j
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (t x l).le
  have g (z) (j : z ∈ D) : ∃ v, ∀ᶠ n in atTop, F n z = v := by
    obtain ⟨x,l,rfl⟩ := j
    exact ⟨_,at_rat x ((t x l).trans (by norm_num))⟩
  obtain ⟨G,k,l⟩ := limit zero_lt_one (add_nonneg (norm_nonneg _) (norm_nonneg _)) d b i s g
  refine ⟨G,k,fun x q => ?_⟩
  have a : ((x:ℝ):ℂ) ∈ ball (0:ℂ) (1/4) := by
    rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
  exact tendsto_nhds_unique (l _ a)
    (tendsto_const_nhds.congr' ((at_rat x (q.trans (by norm_num))).mono fun _ h => h.symm))

#print axioms LocalHankel.interior
end LocalHankel
