-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.Films.LeadingRay

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Exterior YM.Stationary Finset
open scoped InnerProductSpace

private theorem infinitesimal_invariance {G : Gauge} (s : Ink G 2 → ℝ)
    (hs : s ∈ paints G 2) (u x y : G.Color) :
    iris s (G.ad u x) y = -iris s x (G.ad u y) := by
  let F := LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
    (G.Color →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (G.Color →L[ℝ] ℝ)).toLinearMap ∘ₗ iris s)
  let X (t : ℝ) := G.adjoint (G.lieExp (t • u)) x
  let Y (t : ℝ) := G.adjoint (G.lieExp (t • u)) y
  have dx : HasDerivAt (F ∘ X) (F (G.ad u x)) 0 :=
    F.hasFDerivAt.comp_hasDerivAt 0 (color_pitch u x)
  have dy : HasDerivAt Y (G.ad u y) 0 := color_pitch u y
  have diff := dx.clm_apply dy
  have fixed t : F (X t) (Y t) = F x y := iris_tones s hs ..
  simp_rw [Function.comp_apply,fixed] at diff
  have zero := diff.unique (hasDerivAt_const _ _)
  rw [show X 0 = x by simp [X],show Y 0 = y by simp [Y]] at zero
  exact eq_neg_of_add_eq_zero_left zero

/-- Every adjoint-invariant real two-color array on a simple source group
    is the scalar metric, without assuming symmetry of the array. -/
theorem invariant_color_pair {G : Gauge} (hG : G.Simple) (s : Ink G 2 → ℝ)
    (hs : s ∈ paints G 2) : ∃ k : ℝ, ∀ x y, iris s x y = k * inner ℝ x y := by
  let B := iris s
  have skew (x y : G.Color) : G.ad y x = -G.ad x y := by
    apply G.colorMat_injective
    simp only [G.colorMat_ad,map_neg]
    abel
  have invariant (x y z : G.Color) : B (G.ad x y) z = -B y (G.ad x z) :=
    infinitesimal_invariance s hs x y z
  have cycle (x y z : G.Color) : B (G.ad x y) z = B x (G.ad y z) := by
    have h := invariant y x z
    rw [skew x y,map_neg,LinearMap.neg_apply,neg_inj] at h
    exact h
  let I := LinearMap.ker (B - B.flip)
  have belongs (x y : G.Color) : G.ad x y ∈ I := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    change B (G.ad x y) z - B z (G.ad x y) = 0
    apply sub_eq_zero.mpr
    calc
      B (G.ad x y) z = B x (G.ad y z) := cycle x y z
      _ = -B x (G.ad z y) := by rw [skew z y,map_neg]
      _ = B (G.ad z x) y := (invariant z x y).symm
      _ = B z (G.ad x y) := cycle z x y
  have whole : I = ⊤ := by
    rcases hG.ideals I (fun x y _ => belongs x y) with empty | all
    · obtain ⟨x,y,h⟩ := hG.nonabelian
      have fixed := belongs x y
      rw [empty,Submodule.mem_bot] at fixed
      exact False.elim (h fixed)
    exact all
  apply Gauge.invariant_scalar hG B ?_ invariant
  intro x y
  have hx : x ∈ I := whole.symm ▸ Submodule.mem_top
  have eqn := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  exact sub_eq_zero.mp eqn

private theorem real_color_matrix {G : Gauge} (hG : G.Simple) (s : Ink G 2 → ℝ)
    (hs : s ∈ paints G 2) (i j k : G.ColorIndex) :
    s ![i,j] = if i=j then s ![k,k] else 0 := by
  obtain ⟨w,scalar⟩ := invariant_color_pair hG s hs
  let e := EuclideanSpace.basisFun G.ColorIndex ℝ
  have entry (i j : G.ColorIndex) : iris s (e i) (e j) = s ![i,j] := by
    rw [iris_apply,Finset.sum_eq_single ![i,j]]
    · simp [e]
    · intro b _ hb
      by_cases hi : b 0 = i
      · have hj : b 1 ≠ j := fun h => hb (funext fun l => by fin_cases l <;> assumption)
        simp [e,hj]
      simp [e,hi]
    simp
  split_ifs with equal
  · subst j
    rw [← entry i i,← entry k k,scalar,scalar,e.inner_eq_one,e.inner_eq_one]
  rw [← entry i j,scalar,e.inner_eq_zero equal,mul_zero]

/-- For arbitrary ordered lattice momenta and directions, the full complex
    two-wave Taylor coefficient is its value at any common color times the
    orthonormal color metric. -/
theorem finite_two_wave_color_matrix {G : Gauge} (hG : G.Simple) {n : Side}
    {P : Link G n → ℝ} (regular : AnalyticAt ℝ P 0) (invariant : Stained G P)
    (q : Fin 2 → Site n) (d : YM.Stationary.Run 2) (i j k : G.ColorIndex) :
    noteAt P 2 (glyph q ![i,j] d) =
      if i=j then noteAt P 2 (glyph q ![k,k] d) else 0 := by
  have fixed := film_proof q d regular invariant
  have re := real_color_matrix hG _ fixed.1 i j k
  have im := real_color_matrix hG _ fixed.2 i j k
  split_ifs with equal
  · exact Complex.ext (by simpa only [if_pos equal] using re) (by simpa only [if_pos equal] using im)
  exact Complex.ext (by simpa only [if_neg equal,Complex.zero_re] using re)
    (by simpa only [if_neg equal,Complex.zero_im] using im)

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.invariant_color_pair
#print axioms OctoberRecovery.Stationary.finite_two_wave_color_matrix
