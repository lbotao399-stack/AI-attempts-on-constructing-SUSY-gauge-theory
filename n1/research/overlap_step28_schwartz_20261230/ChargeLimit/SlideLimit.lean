import ChargeLimit.SlideExpansion

/-! The actual joint Schur coefficient of the integrated, cutoff Wilson density. No expansion data or optimizers are assumed. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

def coefficient (β : ℝ) (c : SU2 → ℝ) (P : ℝ → GaugeField N) :=
  limUnder (𝓝[≠] 0) (fun t => rate β c (P t) / t^2)

theorem positive (hc : IsCutoff c) (k : Tangent P A) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ β : ℝ, 0 < TreeHaar.density β c (P t) :=
  ((Laplace.tendsto_cold k).eventually (Laplace.cold_limit hc N)).mono fun _ h => h.1

theorem exact_coefficient (K : Force.Collar c) (hP : Smooth P) (k : Tangent P A) (hb : 0 < β) :
    coefficient β c P = Tree.effective A / 4 - 4 * (expansion K hP k).coefficient β 0 := by
  rw [coefficient,((expansion K hP k).small_field K.valid (represents K hP k)
    (Laplace.tendsto_cold k) hb).limUnder_eq]
  ring

theorem fixed_temperature (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) (hb : 0 < β) :
    Tendsto (fun t => rate β c (P t) / t^2) (𝓝[≠] 0) (𝓝 (coefficient β c P)) := by
  obtain ⟨K⟩ := Force.collar hc
  have ht := (expansion K hP k).small_field hc (represents K hP k) (Laplace.tendsto_cold k) hb
  rwa [coefficient,ht.limUnder_eq]

theorem agree (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Tendsto (fun p : ℝ × ℝ => rate p.1 c (P p.2) / p.2^2)
      punctured (𝓝 (Tree.effective A/4)) ∧
    Tendsto (fun β => coefficient β c P) atTop (𝓝 (Tree.effective A/4)) ∧
    Tendsto (fun t => limUnder atTop (fun β => rate β c (P t) / t^2))
      (𝓝[≠] 0) (𝓝 (Tree.effective A/4)) := by
  obtain ⟨K⟩ := Force.collar hc
  exact (expansion K hP k).agree hc (represents K hP k) k

theorem integrated (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Tendsto (fun p : ℝ × ℝ =>
      ((4/p.1) * (Real.log (TreeHaar.density p.1 c (1:GaugeField N)) -
        Real.log (TreeHaar.density p.1 c (P p.2)))) / p.2^2)
      ((atTop : Filter ℝ) ×ˢ 𝓝[≠] (0:ℝ))
      (𝓝 ((∑ a, Whitney.schur (A a)) / 4)) :=
  (agree hc hP k).1

theorem canonical (hc : IsCutoff c) (A : Tree.Links N) :
    Tendsto (fun p : ℝ × ℝ => rate p.1 c (Tree.lift A p.2) / p.2^2)
      punctured (𝓝 (Tree.effective A/4)) :=
  (agree hc (lifted A) (Tree.lifted A)).1

theorem response (hc : IsCutoff c) (A : Tree.Links N) :
    Tendsto (fun β => coefficient β c (Tree.lift A)) atTop (𝓝 (Tree.effective A/4)) :=
  (agree hc (lifted A) (Tree.lifted A)).2.1

end Model

end ChargeLimit.Thermal
