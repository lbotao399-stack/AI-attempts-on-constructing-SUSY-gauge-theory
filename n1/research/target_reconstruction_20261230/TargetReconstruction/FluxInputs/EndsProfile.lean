import TargetReconstruction.FluxInputs.Nodes
import TargetReconstruction.BoundaryValues.Tensor

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

abbrev Spatial := Fin 3 → ℝ

/-- Every compact spatial cutoff remains compact under dilation. -/
theorem scaledCompact {b : Spatial → ℝ} (hb : HasCompactSupport b)
    {r : ℝ} (hr : 0 < r) : HasCompactSupport (fun y : Spatial => b fun i => y i / r) := by
  have e : (fun y : Spatial => b fun i => y i / r) = fun y => b (r⁻¹ • y) := by
    funext y; congr 1; funext i; simp [div_eq_inv_mul]
  rw [e]
  exact hb.comp_smul (inv_ne_zero hr.ne')

/-- A product of a time and a spatial cutoff has compact support in spacetime. -/
theorem productCompact {t : ℝ → ℝ} {b : Spatial → ℝ} (ht : HasCompactSupport t)
    (hb : HasCompactSupport b) :
    HasCompactSupport (fun x : Space => (↑(t (x 3)) : ℂ) * ↑(b fun i => x i.castSucc)) := by
  let f : Spatial × ℝ → Space := fun p => inSpace p.1 + EuclideanSpace.single 3 p.2
  have cf : Continuous f := by
    apply ContDiff.continuous (𝕜 := ℝ) (n := ∞)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> simp [f,inSpace,Fin.snoc] <;> fun_prop
  apply HasCompactSupport.of_support_subset_isCompact ((hb.isCompact.prod ht.isCompact).image cf)
  intro x hx
  refine ⟨(fun i => x i.castSucc,x 3), ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩,?_⟩
  · intro h; exact hx (by simp [h])
  · intro h; exact hx (by simp [h])
  ext i
  fin_cases i <;> simp [f,inSpace,Fin.snoc]

/-- Normalized bump functions provide a charge sequence. -/
theorem exists_seq : ∃ h, IsChargeSequence h := by
  let t := (Boundary.bump ℝ).normed volume
  let b := Boundary.bump Spatial
  have ht : HasCompactSupport t := (Boundary.bump ℝ).hasCompactSupport_normed
  have dt : ContDiff ℝ ∞ t := (Boundary.bump ℝ).contDiff_normed
  have aux (R : ℕ) : ∃ f : Test, ∀ x, f x = t (x 3) * b fun i => x i.castSucc / (R+1) := by
    have hc := productCompact ht (scaledCompact b.hasCompactSupport
      (by positivity : 0 < (R : ℝ) + 1))
    refine ⟨hc.toSchwartzMap (ContDiff.mul (ofRealCLM.contDiff.comp (dt.comp ?_))
      (ofRealCLM.contDiff.comp (b.contDiff.comp ?_))), fun _ => rfl⟩
    · fun_prop
    · fun_prop
  choose h hh using aux
  refine ⟨h,t,b,ht,(Boundary.bump ℝ).integral_normed,?_,b.hasCompactSupport,hh⟩
  exact eventually_of_mem (Metric.closedBall_mem_nhds _ (show 0 < b.rIn from b.rIn_pos))
    fun _ h => b.one_of_mem_closedBall h

/-- Both factors of a charge sequence inherit smoothness from its first term. -/
theorem factors {h : ℕ → Test} {t : ℝ → ℝ} {b : Spatial → ℝ}
    (ht : ∫ s, t s = 1) (hb : ∀ᶠ y in 𝓝 0, b y = 1)
    (e : ∀ x, h 0 x = t (x 3) * b fun i => x i.castSucc / ((0 : ℕ)+1)) :
    ContDiff ℝ ∞ t ∧ ContDiff ℝ ∞ b := by
  have nz : ∃ s, t s ≠ 0 := by
    by_contra! hn
    simp [hn] at ht
  obtain ⟨s,hs⟩ := nz
  have sm : ContDiff ℝ ∞ (fun x : Space => (h 0 x).re) := reCLM.contDiff.comp ((h 0).smooth ⊤)
  constructor
  · have eq : t = fun r => (h 0 (EuclideanSpace.single 3 r)).re := by
      funext r
      have hi (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
      simp [e,hi,show (fun _ : Fin 3 => (0:ℝ)) = 0 from rfl,hb.self_of_nhds]
    rw [eq]
    exact sm.comp (by apply (contDiff_piLp 2).mpr; intro i; fin_cases i <;> simp <;> fun_prop)
  let p := fun a : Spatial => inSpace a + EuclideanSpace.single 3 s
  have dp : ContDiff ℝ ∞ p := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> simp [p,inSpace,Fin.snoc] <;> fun_prop
  have eq : b = fun a => (h 0 (p a)).re / t s := by
    funext a
    have hi (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
    have sn : Fin.snoc (α := fun _ => ℝ) a 0 3 = 0 := Fin.snoc_last ..
    simp [e,p,inSpace,hi,sn,mul_div_cancel_left₀ _ hs]
  rw [eq]
  exact (sm.comp dp).div_const _

end
end TargetReconstruction.Flux.Ends
