import XuGap.SharpLowObservation
import XuGap.SharpLowEntries

/-!
# One row rule on a space of complete history draws

The same rule is used on both sides of the success event. The sharp
cut, full observer and row can all depend on the same draw.
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {u : Ω → Config n} {M : Ω → Fine n →ₗ[ℂ] Y} {f : Ω → Fine n →ₗ[ℂ] Z}
    (q : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hu : Measurable u) (hm : Borel M)
include hu hm

theorem reconstruct_borel :
    Borel (fun ω => reconstruct (u ω) (M ω) q hc hc') :=
  hm.initial.recover hc hc' (bottom_borel q hu)

theorem read_borel (hf : Borel f) :
    Borel (fun ω => read (u ω) (M ω) q hc hc' (f ω)) :=
  output_measurable hc hc' hm (bottom_borel q hu) hf

theorem changed_borel (hf : Borel f) :
    Borel (fun ω => (f ω).comp (reconstruct (u ω) (M ω) q hc hc')) :=
  hf.comp (reconstruct_borel q hc hc' hu hm)

theorem carried (hf : Borel f) :
    ∃ F : Ω → Y →ₗ[ℂ] Z, Borel F ∧
      (∀ ω y, (1-c^2) * ‖F ω y‖^2 ≤ ‖(f ω).toContinuousLinearMap‖^2 * ‖y‖^2) ∧
      (∀ ω x, F ω (normalized (M ω) x) =
        f ω (reconstruct (u ω) (M ω) q hc hc' x)) ∧
      (∀ ω, Visible (u ω) (M ω) q c → ∀ x, Low (basis (u ω)) (energy (u ω)) q x →
        F ω (normalized (M ω) x) = f ω x) ∧
      (∀ ω (g : Y →ₗ[ℂ] Z), f ω = g.comp (M ω) → ∀ x,
        F ω (normalized (M ω) x) = f ω x) := by
  refine ⟨fun ω => read (u ω) (M ω) q hc hc' (f ω),read_borel q hc hc' hu hm hf,
    fun _ => row_bound hc hc' _ _ _,fun _ => read_back _ _ _ _ _ _,?_,?_⟩
  · intro ω hv x hx
    rw [read_back,hv.fixed hc hc' hx]
  · intro ω g h x
    dsimp only
    rw [h]
    exact earlier (u ω) (M ω) q hc hc' g x

#print axioms XuGap.SharpLow.reconstruct_borel
#print axioms XuGap.SharpLow.read_borel
#print axioms XuGap.SharpLow.changed_borel
#print axioms XuGap.SharpLow.carried

end XuGap.SharpLow
