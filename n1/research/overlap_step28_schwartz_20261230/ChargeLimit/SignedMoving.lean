import ChargeLimit.SignedRatio
import ChargeLimit.SignedResponse

/-! Transfer all constant coefficient responses to the true signed conditional ratio, allowing a moving external insertion. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

variable {B : GaugeField N → Grassmann N} {Y : ℝ → Equation.Mark N} {X : Grassmann N}

lemma test_cont (hc : IsCutoff c) (k : Tangent P A)
    (hb : Weak (fun t => B (P t))) (X : Grassmann N) :
    ContinuousAt (fun t => test (P t) (B (P t)) X) 0 := by
  have he := ((gaussian hc k).mul ((Weak.const X).mul hb)) berezinOn
  have hn : vacuum (P 0) ≠ 0 := by rw [k.cold]; exact cold N
  exact ((vac_cont hc k).inv₀ hn).mul he

lemma moving (hc : IsCutoff c) (k : Tangent P A)
    (hb : Weak (fun t => B (P t)))
    (h : ∀ φ : Grassmann N →ₗ[ℂ] ℂ, Model.Reads c P (fun β U => φ (Y β U)) (φ X)) :
    Model.Reads c P (fun β U => test (fermionLinks U) (B (fermionLinks U)) (Y β U))
      (test 1 (B 1) X) := by
  let b := Module.finBasis ℂ (Grassmann N)
  have ht := Model.Reads.sum fun i => (h (b.coord i)).coarse
    (fun V => test V (B V) (b i)) (test_cont (B:=B) hc k hb (b i))
  have ex (V : GaugeField N) (Z : Grassmann N) :
      test V (B V) Z = ∑ i, b.coord i Z * test V (B V) (b i) :=
    Tame.expand (fun _ : Unit => Z) (test V (B V)) ()
  have hh : (fun β U => test (fermionLinks U) (B (fermionLinks U)) (Y β U)) =
      fun β U => ∑ i, b.coord i (Y β U) *
        test (fermionLinks U) (B (fermionLinks U)) (b i) :=
    funext fun β => funext fun U => ex _ _
  rw [hh,ex 1 X]
  rw [k.cold] at ht
  exact ht

theorem transfer (hc : IsCutoff c) (k : Tangent P A)
    (hb : Weak (fun t => B (P t)))
    (hy : ∀ β > 0, Tame (Equation.weight (wilsonFamily N β hc) (Y β)))
    (hi : ∀ β > 0, TreeHaar.Invariant (Y β))
    (h : ∀ φ : Grassmann N →ₗ[ℂ] ℂ, Model.Reads c P (fun β U => φ (Y β U)) (φ X)) :
    CResponds (fun β t => ratio β hc (Y β) (B (P t)) (P t)) (test 1 (B 1) X) := by
  apply (moving (B:=B) hc k hb h).response.congr
  intro β hβ t
  rw [reduce hc (hy β hβ) (hi β hβ)]
  simp only [averageC,Model.product,TreeHaar.product]

end Signed

end ChargeLimit.Thermal
