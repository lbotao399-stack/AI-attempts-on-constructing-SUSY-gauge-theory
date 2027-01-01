import Mathlib.MeasureTheory.Integral.Prod

/-! Undivided Fubini identity for the exact physical retained/auxiliary
coordinate measure; complex scalar and vector readings are both covered.
No pointwise division by a vacuum weight. -/
noncomputable section
namespace B7ActualOldUndividedFiber
open MeasureTheory
variable {Raw L A V:Type*}
  [MeasurableSpace Raw] [MeasurableSpace L] [MeasurableSpace A]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable (μ:Measure Raw) (ν:Measure L) (η:Measure A) [SigmaFinite ν] [SigmaFinite η]
variable (e:Raw≃ᵐ L×A) (he:MeasurePreserving e μ (ν.prod η))

def rawFiber (F:Raw→V) (l:L) : V := ∫ a, F (e.symm (l,a)) ∂η

include he

theorem raw_integral (F:Raw→V) (hF:Integrable F μ) :
    ∫ u,F u ∂μ = ∫ l, rawFiber η e F l ∂ν := by
  have hi := he.symm e
  have hI : Integrable (F ∘ e.symm) (ν.prod η) :=
    (hi.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  rw [←hi.integral_comp' F]
  exact integral_prod (fun x=>F (e.symm x)) hI

def effectiveScalar (g:Raw→ℂ) (l:L) : ℂ := ∫ a,g (e.symm (l,a)) ∂η

theorem retained_vector (g:Raw→ℂ) (F:L→V)
    (hF:Integrable (fun u=>g u • F (e u).1) μ) :
    ∫ u,g u • F (e u).1 ∂μ =
      ∫ l,effectiveScalar η e g l • F l ∂ν := by
  rw [raw_integral μ ν η e he _ hF]
  apply integral_congr_ae
  filter_upwards [] with l
  simp [rawFiber,effectiveScalar,integral_smul_const]

theorem retained_scalar (g:Raw→ℂ) (F:L→ℂ)
    (hF:Integrable (fun u=>g u * F (e u).1) μ) :
    ∫ u,g u * F (e u).1 ∂μ =
      ∫ l,effectiveScalar η e g l * F l ∂ν := by
  simpa [smul_eq_mul] using retained_vector μ ν η e he g F hF

theorem raw_normalized_read (g W R:Raw→ℂ)
    (hW:Integrable (fun u=>g u*W u) μ)
    (hR:Integrable (fun u=>g u*R u) μ) :
    (∫ u,g u*R u ∂μ)/(∫ u,g u*W u ∂μ) =
      (∫ l,rawFiber η e (fun u=>g u*R u) l ∂ν)/
        (∫ l,rawFiber η e (fun u=>g u*W u) l ∂ν) := by
  rw [raw_integral μ ν η e he _ hR,raw_integral μ ν η e he _ hW]

end B7ActualOldUndividedFiber
