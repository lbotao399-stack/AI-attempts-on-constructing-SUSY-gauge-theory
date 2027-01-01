import TargetReconstruction.Rotation.BigFluxBoxes
import TargetReconstruction.Rotation.BigFluxCurrent

/-! # The angular flux through a box containing the word -/

namespace TargetReconstruction.Rotation
open Complex MeasureTheory Filter Paper Flux.Bump
open scoped Topology ContDiff
noncomputable section
namespace Boxes

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V}

theorem shift (E : RightAngles o G) (hx : Function.Injective x)
    {i : Fin k} {f : Space → ℝ} (hf : Cut x i f) (ρ σ : Fin 4) (c : Space) :
    charge f (centered G T ρ σ x u 0) =
      (c ρ : ℂ) * charge f (stress G T x u σ) - (c σ : ℂ) * charge f (stress G T x u ρ) +
        charge f (centered G T ρ σ x u c) := by
  have h (p : Space) : density f (centered G T ρ σ x u 0) p =
      (c ρ : ℂ) * density f (stress G T x u σ) p - (c σ : ℂ) * density f (stress G T x u ρ) p +
        density f (centered G T ρ σ x u c) p := by
    unfold density
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [centered, moment, map_zero, Complex.real_smul,
      show coord ρ c = (c ρ : ℂ) from rfl, show coord σ c = (c σ : ℂ) from rfl]
    ring
  have hi (ν : Fin 4) := hf.integrable (stress_smooth (T := T) (u := u) E hx ν)
  have h₁ := (hi σ).const_mul (c ρ : ℂ)
  have h₂ := (hi ρ).const_mul (c σ : ℂ)
  have h₃ := hf.integrable (centered_smooth (T := T) (u := u) E hx ρ σ c)
  unfold charge
  simp only [h]
  have h₁₂ : Integrable (fun p => (c ρ : ℂ) * density f (stress G T x u σ) p -
      (c σ : ℂ) * density f (stress G T x u ρ) p) := h₁.sub h₂
  rw [integral_add h₁₂ h₃, integral_sub h₁ h₂, integral_const_mul, integral_const_mul]
  ring

theorem spin_charge (E : RightAngles o G) (L : StressLaws o G T S n)
    {x : Fin (k+1) → Space} {u : Fin (k+1) → V} (hx : Function.Injective x)
    {i : Fin (k+1)} {f : Space → ℝ} (hf : Cut x i f) (ρ σ : Fin 4) :
    charge f (centered G T ρ σ x u (x i)) =
      G (k+1) x (Function.update u i (S ρ σ (u i))) +
        n ρ σ (u i) * G k (fun j => x (i.succAbove j)) (fun j => u (i.succAbove j)) := by
  apply charge_eq hf (centered_smooth E hx ρ σ (x i)) (centered_div E L hx ρ σ (x i))
  have he (ν : Fin 4) (p : Space) :
      coord ν p - coord ν (x i) = ((p - x i) ν : ℂ) := by
    rw [← map_sub]
    rfl
  have hc : centered G T ρ σ x u (x i) = fun μ p =>
      ((p - x i) ρ : ℂ) * stress G T x u σ μ p -
      ((p - x i) σ : ℂ) * stress G T x u ρ μ p := by
    funext μ p
    simp only [centered, moment, he]
  rw [hc]
  exact L.spin ρ σ k i u x hx

theorem sum_charge (E : RightAngles o G) (L : StressLaws o G T S n)
    (hx : Function.Injective x) {b : Fin k → Space → ℝ} (hb : ∀ i, Cut x i (b i))
    (ρ σ : Fin 4) :
    (∑ i, charge (b i) (centered G T ρ σ x u 0)) =
      infinitesimal G S ρ σ x u + numbers G n ρ σ x u := by
  cases k with
  | zero => simp [infinitesimal, numbers]
  | succ k =>
    unfold infinitesimal
    rw [numbers, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm (ν : Fin 4) := charge_eq (hb i) (stress_smooth (T := T) (u := u) E hx ν)
      (stress_div E L hx ν) (L.momentum ν _ i u x hx)
    rw [shift E hx (hb i) ρ σ (x i), hm, hm, spin_charge E L hx (hb i), add_assoc]

end Boxes

open Boxes

theorem bigFlux : BigFlux := by
  intro V _ _ o G T S n E L ρ σ _ k x u hx r hr h
  choose b hb hs using cut_exists hx h
  have he : angular G T ρ σ x u = centered G T ρ σ x u 0 := by
    funext μ p
    simp only [centered, moment, map_zero, sub_zero]
    rfl
  rw [he]
  exact (outer hr hb hs (centered_smooth E hx ρ σ 0) (centered_div E L hx ρ σ 0)).trans
    (sum_charge E L hx hb ρ σ)

end
end TargetReconstruction.Rotation
