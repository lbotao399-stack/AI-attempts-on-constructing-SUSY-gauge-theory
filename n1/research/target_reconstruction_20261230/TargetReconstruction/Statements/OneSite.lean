import TargetReconstruction.Statements.TargetCutoffs

/-!
# Local fields from one site, and lattice differences: statements (Step 14)

`SiteFields o N` asks for fields at all sites, with covariance under each step. `FromOneSite` says that a field at the site `0` is enough: the steps carry it to all other sites. The way around the torus closes, since `N` steps
in one direction change the sign of each generator once, which is the parity, and the labels get `o.par` once, at the seam. So products of links and gluinos near one site, with any labels, give local fields.

`Difference` is the lattice form of "the derivative of a local field is a local field" (`LabelLaws.derivative`): if the field `v'` at the site `0` is the lattice difference of the field `v`,
then in each word `v'` with the test function `f` is `v` with the difference of `f`.
This is exact at each cutoff. The limit of the cutoff is not treated here: the test function on the right depends on the spacing.

This file has definitions only.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

/-- **One site is enough.** -/
def FromOneSite : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (N : ℕ+) (φ : V →ₗ[ℂ] (GaugeField (N*2) → Grassmann N)),
    (∀ v (r : Grassmann N →ₗ[ℂ] ℂ), Measurable (fun U => r (φ v U)) ∧ ∃ C, ∀ U, ‖r (φ v U)‖ ≤ C) → (∀ v U, φ (o.par v) U = gluinoParity (φ v U)) →
      ∃! F : SiteFields o N, ∀ v, F.φ v 0 = φ v

/-- **Summation by parts.** `stepGluino μ (F.φ v 0 (stepLinks μ U))` is the field `v` at the site `e_μ`. The spacing is `d / N`. -/
def Difference : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (N : ℕ+) (F : SiteFields o N) (d β : ℝ) (c : SU2 → ℝ) (μ : Fin 4) (v v' : V),
    0 < d → IsCutoff c → (∀ U, F.φ v' 0 U = ((N / d : ℝ) : ℂ) • (stepGluino μ (F.φ v 0 (stepLinks μ U)) - F.φ v 0 U)) →
    ∀ (u u' : Word V) (f f' : Test), (∀ x : Space, f' x = ((N / d : ℝ) : ℂ) * (f (x - (d / N) • EuclideanSpace.single μ 1) - f x)) →
      F.value d β c (u ++ (v',f) :: u') = F.value d β c (u ++ (v,f') :: u')

end
end TargetReconstruction
