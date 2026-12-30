import ActualRPLimit
import CompactCore
import CanonicalSourceFlow

/-! Step18→19(a) end-to-end *receiver*, with exact source obligations.
The chain consumes the actual cutoff/volume hierarchy on compact halfwords,
extends to full words via source convergence, applies scalar subset congruence,
then constructs the normalized OS space and bounded translations from the SAME
physical hierarchy. This does not discharge the physical source suppliers. -/
noncomputable section
open Filter
open scoped Topology BigOperators ComplexOrder Matrix SchwartzMap
namespace Step18Prep
open Step18.Canonical YM.Analysis

/-- All necessary reflection data before the physical scalar correction.
The local embedding is intended to be the compact strict-half core.
Every positivity conclusion is derived, not a field of this structure. -/
structure RPSourceData (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) where
  approx : ℕ → HalfWord axis u → CompactHalfWord axis u
  cutoff : ℕ → ℕ → RawHierarchy
  period : ℕ → RawHierarchy
  cutoff_limit : ∀ d k l f,
    Tendsto (fun j => cutoff d j k l f) atTop (𝓝 (period d k l f))
  volume_limit : ∀ k l f,
    Tendsto (fun d => period d k l f) atTop (𝓝 (S k l f))
  comparison : ∀ m (w : Fin m → CompactHalfWord axis u), ∀ᶠ d in atTop,
    ∃ (A M : ℕ → ℝ) (C : ℝ), 1 ≤ M 0 ∧
     (∀ j, 3 * M j ≤ M (j+1)) ∧
     ∀ᶠ t in atTop, ∀ᶠ j in atTop,
       ∃ B : Matrix (Fin m) (Fin m) ℂ, B.PosSemidef ∧
         ∀ i l, ‖B i l - rawHalfGram (cutoff d j) P R axis u (w i).val (w l).val‖ ≤
                   A t * (1/2:ℝ)^(j-t) + C * (M (t-1))^(-(1/20:ℝ))
  approx_limit : ∀ x y, Tendsto
    (fun n => halfGram S P R axis u (approx n x).val (approx n y).val)
    atTop (𝓝 (halfGram S P R axis u x y))

theorem RPSourceData.positive {S P R axis u}
    (d : RPSourceData S P R axis u) :
    NNKernel (halfGram S P R axis u) := by
  have h := actualCanonicalLocalPSD axis u (fun w : CompactHalfWord axis u => w.val) d.cutoff d.period S P R
    d.cutoff_limit d.volume_limit d.comparison
  exact PSD_of_word_approx _ _ h d.approx d.approx_limit

/-- Source-level Step18→19(a) with the actual Target unit normalization,
and no separately postulated positive kernel or bounded Hilbert operators.
The field matrix, product test, scalar identity, physical cutoff comparison
and contact convergence remain explicit source inputs. -/
theorem reconstructOfSourceData {S S' P R axis u} (q : ℝ)
    (d : RPSourceData S P R axis u)
    (A : HalfWord axis u → HalfWord axis u →₀ ℂ)
    (hid : ∀ x y, halfGram S' P R axis q x y =
      correctedKernel (halfGram S P R axis u) A (x.translateNormal u) (y.translateNormal u))
    (hreg : Step19Prep.Canonical.TranslationRegularity S' P R axis q)
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : Paper.SU2 → ℝ)
    (Z : ℕ → Matrix Paper.Field Paper.Field ℂ)
    (hden : ∀ n, Paper.latticeIntegral (N := N n) (β n) c (fun _ => 1) ≠ 0)
    (hlim : Tendsto (fun n => Paper.latticeCorrelation (N := N n)
      (a n) (β n) c (Z n) Fin.elim0 emptyTest) atTop
        (𝓝 (S' 0 Fin.elim0 emptyTest))) :
    ∃ hpos : NNKernel (halfGram S' P R axis q),
      ∃ F : Paper.CanonicalOS.TranslationFlow
        (Step19Prep.Canonical.completion S' P R axis q hpos) hreg.translations,
      ‖Step19Prep.Canonical.vacuum S' P R axis q hpos‖ = 1 ∧
      (∀ t, F.E t (Step19Prep.Canonical.vacuum S' P R axis q hpos) =
          Step19Prep.Canonical.vacuum S' P R axis q hpos) ∧
      (∀ v, F.U v (Step19Prep.Canonical.vacuum S' P R axis q hpos) =
          Step19Prep.Canonical.vacuum S' P R axis q hpos) := by
  have hpos := actualCorrectedPlanePSD S S' P R axis u q d.positive A (fun x => x.translateNormal u) hid
  have hunit := Step19Prep.canonical_unit_of_target_limit N a β c Z _ hden hlim
  exact ⟨hpos, Step19Prep.Canonical.normalized_source_translation_flow S' P R axis q hpos hreg hunit⟩

#print axioms RPSourceData.positive
#print axioms reconstructOfSourceData
end Step18Prep
