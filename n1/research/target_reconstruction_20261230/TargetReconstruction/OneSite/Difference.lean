import TargetReconstruction.Statements.OneSite
import TargetReconstruction.OneSite.Steps
import TargetReconstruction.TargetCutoffs.Wrapped

/-! # Summation by parts for local fields on the lattice -/

namespace TargetReconstruction
open Paper OneSite
open scoped SchwartzMap
noncomputable section

variable {N : ℕ+} {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : ℝ}

private lemma difference_parity (F : SiteFields o N) (μ : Fin 4) (v v' : V) (r : ℂ) (x : Lattice N)
    (h : F.φ v' x = r • (shift N μ (F.φ v x) - F.φ v x)) :
    F.φ (o.par v') x = r • (shift N μ (F.φ (o.par v) x) - F.φ (o.par v) x) := by
  have e (w : V) : F.φ (o.par w) x = parity N (F.φ w x) := funext (F.parity w x)
  rw [e, e, h, map_smul, map_sub, ← Module.End.mul_apply, (shift_parity μ).symm.eq, Module.End.mul_apply]

private lemma difference_all (F : SiteFields o N) (μ : Fin 4) (v v' : V) (r : ℂ)
    (h : F.φ v' 0 = r • (shift N μ (F.φ v 0) - F.φ v 0)) (x : Lattice N) :
    F.φ v' x = r • (shift N μ (F.φ v x) - F.φ v x) := by
  classical
  refine siteInduction (fun y => F.φ v' y = r • (shift N μ (F.φ v y) - F.φ v y)) h ?_ x
  intro y ν ih
  rw [fieldNext F ν y v', fieldNext F ν y v]
  by_cases hs : AtSeam ν y
  · rw [if_pos hs, if_pos hs, difference_parity F μ v v' r y ih, map_smul, map_sub,
      ← Module.End.mul_apply, (shift_comm ν μ).eq, Module.End.mul_apply]
  · rw [if_neg hs, if_neg hs, ih, map_smul, map_sub, ← Module.End.mul_apply, (shift_comm ν μ).eq, Module.End.mul_apply]

private lemma difference_shift (F : SiteFields o N) (hd : 0 < d) (μ : Fin 4) (v : V) (f g : Test)
    (h : ∀ y, g (y + (d / N) • EuclideanSpace.single μ 1) = f y) (U : GaugeField (N*2)) :
    stepGluino μ (F.smeared d v f (stepLinks μ U)) = F.smeared d v g U := by
  classical
  rw [SiteFields.smeared, SiteFields.smeared, map_sum]
  refine Fintype.sum_equiv (Equiv.addRight (unitStep μ)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, map_smul, map_add, F.step, wrappedStep N d true μ x f g hd h, wrappedStep N d false μ x f g hd h]
  by_cases hx : AtSeam μ x
  · simp only [if_pos hx, parTwice, Bool.not_true, Bool.not_false]
    rw [add_comm]
  · simp only [if_neg hx]

private lemma difference_smeared (F : SiteFields o N) (μ : Fin 4) (v v' : V) (r : ℂ)
    (h : F.φ v' 0 = r • (shift N μ (F.φ v 0) - F.φ v 0)) (f : Test) (U : GaugeField (N*2)) :
    F.smeared d v' f U = r • (stepGluino μ (F.smeared d v f (stepLinks μ U)) - F.smeared d v f U) := by
  simp only [SiteFields.smeared, map_sum, map_smul, map_add, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := difference_all F μ v v' r h x
  rw [difference_parity F μ v v' r x hx, hx]
  simp only [Pi.smul_apply, Pi.sub_apply, shift, LinearMap.coe_mk, AddHom.coe_mk, stepObservable]
  rw [← smul_sub, smul_comm r, smul_comm _ r, smul_comm (wrapped d false _ _) r, ← smul_add, smul_sub, smul_sub]
  rw [sub_add_sub_comm]

private lemma difference_test (F : SiteFields o N) (hd : 0 < d) (v : V) (r : ℂ) (g f : Test) (U : GaugeField (N*2)) :
    F.smeared d v (r • (g - f)) U = r • (F.smeared d v g U - F.smeared d v f U) := by
  have w (b : Bool) (y : Space) : wrapped d b (r • (g - f)) y = r * (wrapped d b g y - wrapped d b f y) := by
    let hw : Test →ₗ[ℂ] ℂ := {
      toFun := fun t => wrapped d b t y
      map_add' := (wrappedLinear d b y hd).1
      map_smul' := (wrappedLinear d b y hd).2 }
    change hw (r • (g - f)) = r * (hw g - hw f)
    rw [map_smul, map_sub, smul_eq_mul]
  simp only [SiteFields.smeared, ← Finset.sum_sub_distrib, Finset.smul_sum, w, mul_smul, sub_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_sub, smul_comm r, ← smul_add]
  rw [sub_add_sub_comm]

/-- Moving a forward difference off a field gives the backward shift minus the original test function. -/
theorem difference : Difference := by
  intro V _ _ o N F d β c μ v v' hd hv u u' f f' hf
  let r : ℂ := ((N / d : ℝ) : ℂ)
  let g := SchwartzMap.compSubConstCLM ℂ ((d / N) • EuclideanSpace.single μ (1 : ℝ)) f
  have hg : ∀ y, g (y + (d / N) • EuclideanSpace.single μ 1) = f y := by
    intro y
    simp [g]
  have he : f' = r • (g - f) := by ext y; exact hf y
  have hs (U : GaugeField (N*2)) : F.smeared d v' f U = F.smeared d v f' U := by
    rw [difference_smeared F μ v v' r (funext hv), difference_shift F hd μ v f g hg, he, difference_test F hd]
  unfold SiteFields.value
  congr 1
  funext U
  simp only [List.map_append, List.map_cons, hs]

end
end TargetReconstruction
