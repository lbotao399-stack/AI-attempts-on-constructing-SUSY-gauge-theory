import ChargeLimit.IntrinsicStencil
import ChargeLimit.LatticeComparison

/-! The inner limit in the cutoff is taken for each fixed finite
stencil. The outer limit then increases the resolution. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Intrinsic
open Physical Ordered Tubes Born
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested nested_iff nested_of_limits Track)
variable {k : ℕ} {D E : Data} {L K : Regulators} {B : TestFamily} {P : Patch k}
variable {z y w : ℂ} {F G : Data → ℂ}

lemma cutoff_limit (hc : L.Converges) (b : Stencil k) :
    Tendsto (fun n => combine P (L.finiteTable n) b) atTop (𝓝 (combine P L.table b)) := by
  simp only [combine,Finsupp.linearCombination_apply,Finsupp.sum]
  exact tendsto_finsetSum _ fun a _ => (hc.limit a.1 _ (P.location a.2).1).const_smul _

def weights (h : F ∈ accessible P) : ℕ → Stencil k := Classical.choose h

lemma outer (h : F ∈ accessible P) (hd : Envelope D) :
    Tendsto (fun n => combine P D (weights h n)) atTop (𝓝 (F D)) :=
  Classical.choose_spec h _ hd

def finite (h : F ∈ accessible P) (L : Regulators) (s : Stage) : ℂ :=
  combine P (L.finiteTable s.2) (weights h s.1)

theorem finite_limit (h : F ∈ accessible P) (hc : L.Converges) (hd : Envelope L.table) :
    Tendsto (finite h L) nested (𝓝 (F L.table)) :=
  nested_of_limits _ (Eventually.of_forall fun n => cutoff_limit hc (weights h n)) (outer h hd)

end ChargeLimit.Intrinsic
