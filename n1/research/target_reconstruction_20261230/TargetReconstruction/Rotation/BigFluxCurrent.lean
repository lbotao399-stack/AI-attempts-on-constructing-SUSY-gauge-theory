import TargetReconstruction.Rotation.Nodes
import TargetReconstruction.FluxInputs.BumpCurrent

/-! # Divergence of the angular current away from the insertions -/

namespace TargetReconstruction.Rotation
open Complex MeasureTheory Filter Paper Flux.Bump
open scoped Topology ContDiff
noncomputable section
namespace Boxes

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V}

def stress (G : Points V) (T : Fin 4 → Fin 4 → V) (x : Fin k → Space) (u : Fin k → V)
    (ν μ : Fin 4) (p : Space) : ℂ :=
  G (k+1) (Fin.cons p x) (Fin.cons (T μ ν) u)

theorem stress_smooth (E : RightAngles o G) (hx : Function.Injective x)
    (ν μ : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
    ContDiffAt ℝ ∞ (stress G T x u ν μ) p := by
  have h : ContDiff ℝ ∞ (fun q : Space => (Fin.cons q x : Fin (k+1) → Space)) := by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact contDiff_id
    | succ j => simp only [Fin.cons_succ]; exact contDiff_const
  have hs : ContDiffOn ℝ ∞ (stress G T x u ν μ) (Set.range x)ᶜ :=
    (E.smooth (k+1) (Fin.cons (T μ ν) u)).comp h.contDiffOn
      (fun _ hq => Fin.cons_injective_iff.mpr ⟨hq, hx⟩)
  exact hs.contDiffAt ((Set.finite_range x).isClosed.isOpen_compl.mem_nhds hp)

theorem stress_div (E : RightAngles o G) (L : StressLaws o G T S n)
    (hx : Function.Injective x) (ν : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
    div (stress G T x u ν) p = 0 := by
  have h := L.conserved ν (k+1) 0 (Fin.cons (T 0 ν) u) (Fin.cons p x)
    (Fin.cons_injective_iff.mpr ⟨hp, hx⟩)
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) h
  have hd := (stress_smooth (T := T) (u := u) E hx ν μ p hp).differentiableAt (by simp)
  rw [← hd.lineDeriv_eq_fderiv]
  rfl

def coord (ρ : Fin 4) : Space →L[ℝ] ℂ :=
  ofRealCLM.comp (EuclideanSpace.proj ρ)

def moment (c : Space) (ρ : Fin 4) (U : Fin 4 → Space → ℂ) (μ : Fin 4) (p : Space) : ℂ :=
  (coord ρ p - coord ρ c) * U μ p

theorem moment_smooth (c : Space) (ρ : Fin 4) {U : Fin 4 → Space → ℂ} {μ : Fin 4}
    {p : Space} (h : ContDiffAt ℝ ∞ (U μ) p) :
    ContDiffAt ℝ ∞ (moment c ρ U μ) p :=
  ((coord ρ).contDiff.contDiffAt.sub contDiffAt_const).mul h

theorem moment_div (c : Space) (ρ : Fin 4) {U : Fin 4 → Space → ℂ} {p : Space}
    (h : ∀ μ, DifferentiableAt ℝ (U μ) p) (hd : div U p = 0) :
    div (moment c ρ U) p = U ρ p := by
  have hc := ((coord ρ).hasFDerivAt (x := p)).sub_const (coord ρ c)
  calc
    _ = (coord ρ p - coord ρ c) * div U p + ∑ μ, if ρ = μ then U μ p else 0 := by
      unfold div moment
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [fderiv_fun_mul hc.differentiableAt (h μ), hc.fderiv,
        add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul]
      have he : coord ρ (EuclideanSpace.single μ 1) = if ρ = μ then 1 else 0 := by
        change (((EuclideanSpace.single μ (1 : ℝ)) ρ : ℝ) : ℂ) = _
        by_cases e : ρ = μ <;> simp [e]
      rw [he]
      split <;> simp
    _ = _ := by simp [hd]

def centered (G : Points V) (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4)
    (x : Fin k → Space) (u : Fin k → V) (c : Space) (μ : Fin 4) (p : Space) : ℂ :=
  moment c ρ (stress G T x u σ) μ p - moment c σ (stress G T x u ρ) μ p

theorem centered_smooth (E : RightAngles o G) (hx : Function.Injective x)
    (ρ σ : Fin 4) (c : Space) (μ : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
    ContDiffAt ℝ ∞ (centered G T ρ σ x u c μ) p :=
  (moment_smooth _ _ (stress_smooth E hx σ μ p hp)).sub
    (moment_smooth _ _ (stress_smooth E hx ρ μ p hp))

theorem centered_div (E : RightAngles o G) (L : StressLaws o G T S n)
    (hx : Function.Injective x) (ρ σ : Fin 4) (c p : Space) (hp : p ∉ Set.range x) :
    div (centered G T ρ σ x u c) p = 0 := by
  have hs (ν μ : Fin 4) := stress_smooth (T := T) (u := u) E hx ν μ p hp
  have hd (ν μ : Fin 4) := (hs ν μ).differentiableAt (by simp)
  calc
    _ = div (moment c ρ (stress G T x u σ)) p - div (moment c σ (stress G T x u ρ)) p := by
      unfold div centered
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [fderiv_fun_sub ((moment_smooth c ρ (hs σ μ)).differentiableAt (by simp))
        ((moment_smooth c σ (hs ρ μ)).differentiableAt (by simp))]
      rfl
    _ = stress G T x u σ ρ p - stress G T x u ρ σ p := by
      rw [moment_div _ _ (hd σ) (stress_div E L hx σ p hp),
        moment_div _ _ (hd ρ) (stress_div E L hx ρ p hp)]
    _ = 0 := by
      have h := L.symmetric ρ σ (k+1) 0 (Fin.cons (T ρ σ) u) (Fin.cons p x)
        (Fin.cons_injective_iff.mpr ⟨hp, hx⟩)
      rw [MultilinearMap.map_update_sub, Fin.update_cons_zero, Fin.update_cons_zero] at h
      exact h

end Boxes
end
end TargetReconstruction.Rotation
