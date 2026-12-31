import ChargeLimit.HeatContinuation
import ChargeLimit.OrderedGraph

/-! A sufficient estimate for the ordered graph criterion. Each word
can have its own order of growth. No boundary transform, joint cone
test, Hamiltonian or Wightman theory is part of the input. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

open Reconstruction
variable {D : Data} {l : Fin k → Paper.Field}

def Table (D : Data) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field), ∃ (H : ComplexPoints k → ℂ) (N : ℕ) (C : ℝ),
    Bound H N C ∧ ∀ (f : 𝓢(Points k,ℂ)), TimeOrdered f → D.get l f = project l H f

theorem Boundary.realizes (hf : Boundary H F) (h : Bound H N C)
    (hr : ∀ (f : 𝓢(Points k,ℂ)), TimeOrdered f → D.get l f = project l H f) :
    Realizes D l F := by
  refine ⟨hf.restricted h,fun f hft => (hr f hft).trans ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport f
  · rw [hf.identifies h ((chamber_iff x).mp (hft.2 hx))]
  rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul,zero_mul]

theorem Table.envelope (h : Table D) : Envelope D := by
  intro k l
  obtain ⟨H,N,C,hb,hr⟩ := h l
  obtain ⟨F,hf⟩ := hb.exists_boundary
  exact sample_iff.mpr ⟨F,hf.realizes hb hr⟩

theorem Table.canonical (h : Table D) (l : Fin k → Paper.Field) :
    ∃ N C, Bound (D.extension l) N C := by
  obtain ⟨H,N,C,hb,hr⟩ := h l
  have he := (show Provides D l H from ⟨hb.analytic,hr⟩).eq
  refine ⟨N,C,hb.nonneg,hb.analytic.congr he,fun d hd h1 z hz => ?_⟩
  have ha : z ∈ tube k := by
    have hv := vertical_tube k hd
    have hw : forward (vertical k d) :=
      fun i j hij => weak_iff.mpr (imaginary_diff hv i j hij).gap.le
    simpa only [sub_add_cancel] using add_forward hz hw
  rw [he ha]
  exact hb.estimate d hd h1 z hz

end ChargeLimit.Heat
