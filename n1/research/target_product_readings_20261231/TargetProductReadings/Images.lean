import TargetProductReadings.Covering

/-! The covering read is a finite sum uniformly on a bounded fundamental domain. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

theorem finite_images {d : ℝ} (hd : 0 < d) {f : Space → ℂ} (h : HasCompactSupport f)
    (B : ℝ) : ∃ S : Finset Winding, ∀ y : Space, (∀ i, |y i| ≤ B) →
      ∀ n ∉ S, f (moveBy d n y) = 0 := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport f) from h).isBounded.exists_norm_le
  let L : ℝ := (R+B)/d
  let S : Set Winding := {n | ∀ i, n i ∈ Icc ⌈-L⌉ ⌊L⌋}
  have hs : S.Finite := Set.Finite.pi' (t := fun _ : Fin 4 => Icc ⌈-L⌉ ⌊L⌋)
    (fun _ => finite_Icc _ _)
  refine ⟨hs.toFinset,fun y hy n hn => ?_⟩
  by_contra hnz
  have ht := hR _ (subset_tsupport f (show moveBy d n y ∈ Function.support f from hnz))
  apply hn
  apply hs.mem_toFinset.mpr
  intro i
  have hj := (PiLp.norm_apply_le (moveBy d n y) i).trans ht
  rw [Real.norm_eq_abs] at hj
  change |y i + d * (n i : ℝ)| ≤ R at hj
  obtain ⟨h₁,h₂⟩ := abs_le.mp hj
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hy i)
  refine ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩
  · rw [show -L = (-(R+B))/d from (neg_div _ _).symm,div_le_iff₀ hd]
    linarith
  · exact (le_div_iff₀ hd).mpr (by linarith)

theorem covering_sum {N : ℕ+} {a : ℝ} (ha : 0 < a) (l : Paper.Field)
    {f : Space → ℂ} (hf : HasCompactSupport f) :
    ∃ S : Finset Winding, ∀ x : Lattice N,
      coverRead ((N:ℝ)*a) l f (position a x) =
      ∑ n ∈ S, paritySign l n * f (moveBy ((N:ℝ)*a) n (position a x)) := by
  obtain ⟨S,hS⟩ := finite_images (d := (N:ℝ)*a) (by positivity) hf ((N:ℝ)*a/2)
  exact ⟨S,fun x => tsum_eq_sum fun n hn => by
    rw [hS (position a x) (centered_coord ha x) n hn,mul_zero]⟩

end
end TargetReconstruction.UniformOrder
