import LatticeOpen.Choices
import LatticeCentre.Positive

/-! A one-field consequence of reflection positivity, first in the positive
half of a fixed box, then on arbitrary small patches in that box. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

variable {tr : Trajectory} {D : Notes tr}

def reflected (D : Notes tr) (i : ℕ) (V : Label) (μ : Fin 4) (f : Test) : Prop :=
  Tendsto (fun N => D.z i N (D.θ μ V) (reflT μ f) - star (D.z i N V f)) atTop (𝓝 0)

theorem half (p : ReflectionPositive D) (v : ∀ i N, vac (massless tr) i N ≠ 0)
    (law : OneMap.Covariant D.R) (θ : ∀ μ V, D.θ μ V = Symmetry.lrefl (μ - 1) V) :
    ∀ᶠ i in atTop, ∀ V ∈ D.G, ∀ μ : Fin 4, ∀ f : Test, Inside tr i 1 [(V, f)] →
      (∀ x ∈ tsupport f, 1 ≤ x μ) → reflected D i V μ f := by
  filter_upwards [mean_reflection_of_positive p,
    LatticeOpen.scalarReflection_mean (D := D) law θ] with i a b V hV μ f h hp
  have l := (b V hV μ 1 f one_pos h).sub (a V hV μ 1 f one_pos h hp)
  rw [sub_zero] at l
  apply l.congr'
  refine Eventually.of_forall fun N => ?_
  simp only [Notes.mean, meanScalar, wordVal_single D.R D.z (v i N), star_sub]
  abel

theorem small_patches (g : Grid D) (c : Conventions D) (t : ScalarTranslation D)
    (p : ReflectionPositive D) (v : ∀ i N, vac (massless tr) i N ≠ 0)
    (law : OneMap.Covariant D.R) (θ : ∀ μ V, D.θ μ V = Symmetry.lrefl (μ - 1) V) :
    ∀ᶠ i in atTop, ∀ V ∈ D.G, ∀ (μ : Fin 4) (δ : ℝ) (f : Test), 0 < δ →
      Inside tr i δ [(V, f)] → ∀ x : E4, tsupport f ⊆ Metric.closedBall x 2 → reflected D i V μ f := by
  filter_upwards [to_positive g, half p v law θ, t] with i a b h V hV μ δ f d hin x s
  obtain ⟨q, hq⟩ := a x f s
  let u := shiftT (gridVec D q) f
  have ok : Inside tr i 1 [(V, u)] := by
    intro w hw y hy ν
    obtain rfl := List.mem_singleton.mp hw
    exact (hq y hy ν).2
  obtain ⟨A, e, z, y⟩ := c.orbit V hV
  have gen := z _ (y μ V e)
  have md : 0 < min δ 1 := lt_min d one_pos
  have shrink {j : ℝ} {w : BoundsSplit.Word} (r : min δ 1 ≤ j) (l : Inside tr i j w) :
      Inside tr i (min δ 1) w := fun w hw y hy ν => (l w hw y hy ν).trans (sub_le_sub_left r _)
  apply (b V hV μ u ok (fun y hy => (hq y hy μ).1)).congr'
  filter_upwards [h V hV _ q md, h _ gen _ (reverseCoord μ q) md] with N m n
  have a₁ := m f (shrink (min_le_left _ _) hin) (shrink (min_le_right _ _) ok)
  have a₂ := n (reflT μ f) (refl_in (shrink (min_le_left _ _) hin) μ (D.θ μ V))
  have a₃ := refl_in (shrink (min_le_right _ _) ok) μ (D.θ μ V)
  unfold u at a₃
  rw [refl_shift] at a₃
  simp only [u, refl_shift, a₁, a₂ a₃]

end LatticeCentre

#print axioms LatticeCentre.half
#print axioms LatticeCentre.small_patches
