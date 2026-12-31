import SectorGap.FitScreen
import SectorGap.FitHelly

/-!
# Determinant tests recover joint feasibility with controlled loss

A different interpolating subsystem may be used for each finite family.
There is no maximum over the total space of spectators in either law.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology Metric Handoff

variable {I : Type*} {d : ℕ} {u : I → Row d} {f : stage → I → Row d}

theorem Compatible.subsystem {R : ℝ} {cost : I → ℝ} (hr : 0 < R)
    (ht : ∀ i, 0 < cost i) (good : Compatible (augment R cost u)) (F : Finset I) :
    possible (((d : ℝ) + 1) * R) (fun i => ((d : ℝ) + 1) * cost i) F u 0 := by
  let p : F ⊕ Fin d → I ⊕ Fin d := Sum.map Subtype.val id
  have restrict : Compatible (augment R (fun i : F => cost i) (fun i => u i)) := by
    have eq : augment R cost u ∘ p = augment R (fun i : F => cost i) (fun i => u i) := by
      funext i
      cases i <;> rfl
    exact eq ▸ good.restrict p
  obtain ⟨v,hv⟩ := restrict.finite Sum.inr rfl
  obtain ⟨hc,fit⟩ := (augment_iff hr (fun i : F => ht i)
    (fun i => u i) v (by positivity : 0 ≤ (d : ℝ)+1)).mp hv
  exact ⟨(R : ℂ) • v,hc,fun i hi => by rw [add_zero]; exact fit ⟨i,hi⟩⟩

theorem Screen.tests {R : ℝ} {cost : I → ℝ}
    (h : Screen R cost f) (hr : 0 < R) (ht : ∀ i, 0 < cost i)
    (lim : Tendsto f tails (𝓝 u)) :
    Tests (((d : ℝ) + 1) * R) (fun i => ((d : ℝ) + 1) * cost i) f := by
  intro F _
  apply (possible_limit _ _ F lim).mpr
  exact Compatible.subsystem hr ht ((screen_iff _ _ lim).mp h) F

theorem screen_of_fit {R : ℝ} {cost : I → ℝ}
    (lim : Tendsto f tails (𝓝 u)) (hr : 0 < R) (ht : ∀ i, 0 < cost i)
    {c : Coeff d} (hc : c ∈ closedBall (0 : Coeff d) R)
    (fit : ∀ i, error (u i) c ≤ cost i) : Screen R cost f :=
  (screen_iff _ _ lim).mpr (compatible_of_fit hr ht hc fit)

#print axioms SectorGap.Fit.Compatible.subsystem
#print axioms SectorGap.Fit.Screen.tests
#print axioms SectorGap.Fit.screen_of_fit
end SectorGap.Fit
