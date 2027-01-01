import TargetGenerationWords.Raw
import TargetLabelMotion.Separation

/-! The only scalar read at cutoff is the real part of the finite polarized sum with its original normalized numerator. No absolute values are taken term by term. -/

namespace TargetGenerationWords
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetBareDifferences (moves lifts choose_pair action move_lift)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {σ : V → X.R} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
def rawForm (X : RawArray p N Z) (σ : V → X.R) (Y : Word X.R → ℂ) (z : SumOf V) : ℂ :=
  ∑ i : Fin z.length, ∑ j : Fin z.length,
    conj (z.get i).1 * (z.get j).1 * Y (rawPair X σ (z.get i).2 (z.get j).2)

def finiteGram (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (σ : V → X.R) (z : SumOf V) (m n : ℕ) : ℝ :=
  (rawForm X σ (X.value c β (ψ m) (φ n)) z).re

omit [AddCommGroup V] [Module ℂ V] in
theorem rawForm_limit {Y : ℕ → Word X.R → ℂ} {z : SumOf V}
    (e : ∀ i j : Fin z.length, Tendsto
      (fun n => Y n (rawPair X σ (z.get i).2 (z.get j).2)) atTop
      (𝓝 (W (rawPair X σ (z.get i).2 (z.get j).2)))) :
    Tendsto (fun n => (rawForm X σ (Y n) z).re) atTop (𝓝 (rawForm X σ W z).re) := by
  apply Complex.continuous_re.continuousAt.tendsto.comp
  unfold rawForm
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => (e i j).const_mul _

theorem rawForm_os (h : PeriodicLaws o d T) (l : Limits T W')
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {z : SumOf V} (a : ∀ t ∈ z, future t.2) :
    rawForm X σ W z = form W' (thetaPlus o) (fun i => (z.get i).2)
      (fun i => (z.get i).1) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pair_value h l r st hl (a _ (z.get_mem i)) (a _ (z.get_mem j))]

end
end TargetGenerationWords

#print axioms TargetGenerationWords.rawForm
#print axioms TargetGenerationWords.finiteGram
#print axioms TargetGenerationWords.rawForm_limit
#print axioms TargetGenerationWords.rawForm_os
