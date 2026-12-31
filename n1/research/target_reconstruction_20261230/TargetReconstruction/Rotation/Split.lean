import TargetReconstruction.Rotation.SplitCone
import TargetReconstruction.Rotation.SplitStress
import TargetReconstruction.Rotation.SplitGlue

/-! Cone representations for projected words and the stress tensor tail estimate. -/

namespace TargetReconstruction.Rotation
open Complex MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

namespace Split

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Tensor V} {S : Ix → Ix → V → V} {n : Ix → Ix → V → ℂ}
  {Γ : Finset Tail.Lift} {k : ℕ} {x : Fin k → Space} {R : ℝ}

private def total (G : Points V) (T : Tensor V) (c : Const) (t : ℝ) :=
  ∑ i, ∑ j, ‖corr G T i j t - c i j i j‖

private lemma total_limit (c : Const)
    (hc : ∀ i j, Tendsto (fun t => corr G T i j t - c i j i j) atTop (𝓝 0)) :
    Tendsto (total G T c) atTop (𝓝 0) := by
  have h (i j) := (hc i j).norm
  change Tendsto (fun t => total G T c t) atTop (𝓝 0)
  simpa [total] using tendsto_finsetSum (s := Finset.univ) (fun i _ =>
    tendsto_finsetSum (s := Finset.univ) (fun j _ => h i j))

private lemma total_le (G : Points V) (T : Tensor V) (c : Const) (t : ℝ) (i j : Ix) :
    ‖corr G T i j t - c i j i j‖ ≤ total G T c t := by
  unfold total
  apply le_trans _ (Finset.single_le_sum (f := fun a => ∑ b, ‖corr G T a b t - c a b a b‖)
    (fun _ _ => by positivity) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun b => ‖corr G T i b t - c i b i b‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

private lemma directional (h : PointSpectral) (ha : RightAngles o G) (hc : EuclideanCone o G)
    (hl : StressLaws o G T S n) (c : Const)
    (hv : ∀ i j, Tendsto (fun t => corr G T i j t - c i j i j) atTop (𝓝 0))
    (hg : IsSigns Γ) (ρ σ : Ix) (u : Fin k → V) (hx : Generic x) (hr : Fits x R)
    (μ ν κ : Ix) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ b, Estimate (field o G T Γ ρ σ x u μ ν) (wordPair o G Γ ρ σ x u)
      (total G T c) R κ s b := by
  obtain ⟨d,rfl,rfl⟩ := frame κ s hs
  obtain ⟨i,rfl⟩ := d.π.surjective μ
  obtain ⟨j,rfl⟩ := d.π.surjective ν
  let z := ((d.s i * d.s j : ℝ) : ℂ) * tensorSign i j
  let v := place R (point (T i j))
  let w := orbit o d R x u
  let f := mixed o G v Γ w (coef ρ σ)
  have hw := orbit_past o d hr hx hg u
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_mul,sign_norm]
    rcases d.signs i with a|a <;> rcases d.signs j with b|b <;> simp [a,b]
  refine ⟨z * mass f,?_,?_⟩
  · obtain ⟨B,hB⟩ := (unordered h ha hc Γ w hw (coef ρ σ)).bounded
    refine ⟨B,fun t ht => ?_⟩
    rw [← orbit_axis ha d hr hx hg u ρ σ ht]
    exact hB _ (by simpa using sub_nonneg.mpr ht)
  intro p hp
  let t := d.s 3 * p (d.π 3)
  let a := flip (ray R - d.f p)
  have ea : a 3 = t-R := by simp [a,t,Frame.apply]; ring
  have pa : 0 ≤ a 3 := by rw [ea]; exact sub_nonneg.mpr hp
  have eq : field o G T Γ ρ σ x u (d.π i) (d.π j) p = z * f a :=
    insertion ha hl d hr hx hg u ρ σ i j pa (by simp [a])
  rw [eq,← mul_sub,norm_mul,hz,one_mul]
  have e := mixed_bound h ha hc v (point_past hr.1 _) Γ w hw (coef ρ σ) a pa
  rw [ea] at e
  have es : d.s 3 * t = p (d.π 3) := by
    unfold t
    rw [← mul_assoc, ← sq, sq_eq_one_iff.mpr (d.signs 3),one_mul]
  unfold w v at e
  rw [orbit_axis ha d hr hx hg u ρ σ (t := t) hp,es,
    stress_diag ha hl hr.1 i j _ (hv i j) (t := t) hp] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (total_le G T c t i j) (by norm_num)) (norm_nonneg _))

end Split

open Split

theorem wordCone_of (h : PointSpectral) : WordCone := by
  intro V _ _ o G ha hc Γ hg ρ σ hs k x u hx
  obtain ⟨R,hr⟩ := fits x
  exact ⟨_,_,cone h ha hc hg hs u hx hr⟩

theorem tailSplit_of (h : PointSpectral) : TailSplit := by
  intro V _ _ o G T S n ha hc hl c hp Γ hg ρ σ _ k x u hx
  obtain ⟨R,hr⟩ := fits x
  have hv (i j : Ix) : Tendsto (fun t => corr G T i j t - c i j i j) atTop (𝓝 0) :=
    hp.vanish i j i j
  have ep (t : ℝ) : 0 ≤ total G T c t := by unfold total; positivity
  have main (μ ν : Ix) := glue (total_limit c hv) ep
    (directional h ha hc hl c hv hg ρ σ u hx hr μ ν)
  choose b hb using main
  exact ⟨b,4,R,hr.1,fun p κ hκ μ ν => hb μ ν p κ hκ⟩

end
end TargetReconstruction.Rotation
