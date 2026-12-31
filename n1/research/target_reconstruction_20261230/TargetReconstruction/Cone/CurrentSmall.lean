import TargetReconstruction.Cone.Steps
import TargetReconstruction.Cone.Words
import TargetReconstruction.Cone.PowerBound
import TargetReconstruction.Cone.OddCurrent
import TargetReconstruction.Cone.Mass
import TargetReconstruction.Cone.Heat
import TargetReconstruction.Cone.Far
import TargetReconstruction.Cone.Times
import TargetReconstruction.Cone.Current

/-! # The two plates of the current are small, by the vacuum clause of `FluxLaws` -/

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)} {G : Points V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}

/-- The current with the index `α`. -/
abbrev cur (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (α : Fin 2) (μ : Fin 4) : V := j (current z y μ (Fin.castAdd 2 α))

theorem flows (t : TargetLabels o o' j) (l : LabelLaws G j d δ δstar z y w)
    (f : ∀ α k (u : Fin k → V) x, Function.Injective x → ∀ i, Tendsto (fun r => boxFlux G (cur j z y α) (x i) r x u) (𝓝[>] 0)
      (𝓝 (G k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n))) (α : Fin 2) : Flows o G d (cur j z y α) (δ α) :=
  ⟨fun μ => oddCurrentNode V o o' j z y t μ _, l.conserved _, f α⟩

theorem current_heat (h : RightAngles o G) (J : Fin 4 → V) {η b φ} (hη : TimeBump η) (hb : Bump b) (hφ : Bump φ) (R : ℕ) (t : ℝ) (hR : 1 ≤ R) (ht : 0 < t) :
    HeatLike (gram o G (currentWord J η b φ R t)) t :=
  heatNode V o G h _ _ t ht (bump_wide_slim hη (wideNode b φ hb hφ R hR) ht)

/-- Here, and only here, the vacuum clause is used: `hv`. -/
theorem current_small (h : RightAngles o G) (hd : Derives G d) {J : Fin 4 → V} {D : V →ₗ[ℂ] V} (f : Flows o G d J D) (hv : G 1 0 (fun _ => D (o.star (J 3))) = 0)
    {η b φ} (hη : TimeBump η) (hb : Bump b) (hφ : Bump φ) : Small (fun R t => gram o G (currentWord J η b φ R t)) 1 6 := by
  have := (current_of wordsNode powerNode) V o G d J D h hd (farNode V o G h) f η b φ hη hb hφ
  simp only [hv, mul_zero] at this
  exact timesNode _ 1 6 (current_heat h J hη hb hφ) this

end
end TargetReconstruction.Cone
