import TargetReconstruction.Statements.ConservedFromBreaking

/-! # Two parts of the proof of `ConservedFromBreaking` -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap LineDeriv
noncomputable section

/-- The difference quotient of `f` in the direction `μ`, with the step `a`. -/
def IsQuotient (a : ℝ) (μ : Fin 4) (f q : Test) : Prop := ∀ x, q x = (a : ℂ)⁻¹ * (f (x + a • EuclideanSpace.single μ 1) - f x)

/-- **From differences to derivatives**, by the principle of uniform boundedness: continuous functionals that converge for each test function with support in `K` converge along the difference quotients of `f` too. -/
def DifferenceLimit : Prop :=
  ∀ (L : ℕ → Test →L[ℂ] ℂ) (S : Test → ℂ) (K : Set Space) (f : Test) (μ : Fin 4) (a : ℕ → ℝ) (q : ℕ → Test),
    IsCompact K → tsupport f ⊆ interior K → (∀ g : Test, tsupport g ⊆ K → Tendsto (fun n => L n g) atTop (𝓝 (S g))) →
    (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, IsQuotient (a n) μ f (q n)) →
    Tendsto (fun n => L n (q n)) atTop (𝓝 (S (∂_{(EuclideanSpace.single μ 1 : Space)} f)))

/-- **The finite identity beside separate fields**, for large cutoffs: the breaking term against `f` is the current against the difference quotients of `f`. There is no contact term, and no term at the seam. -/
def FiniteStep : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℝ) (N : ℕ → ℕ+) (F : ∀ n, SiteFields o (N n)) (a b zz yy : ℕ → Fin 4 → ℂ),
    0 < d → Tendsto (fun n => (N n : ℝ)) atTop atTop → SmoothFields F → NearFields F d →
    ∀ α (w : Word V) (f : Test) (q : ℕ → Fin 4 → Test), Separate d (w ++ [(0,f)]) → Central d f → (∀ n μ, IsQuotient (d / N n) μ f (q n μ)) →
      ∀ᶠ n in atTop, (F n).beside d (β n) c 3 w f (fun x => SmearedWard.remainder (β n) (wilsonFamily (N n) (β n) hc) (a n α) (b n α) (zz n α) (yy n α) x α) =
        ∑ μ, (F n).beside d (β n) c 4 w (q n μ) fun x => SmearedWard.mixed (zz n α) (yy n α) x μ α

end
end TargetReconstruction
