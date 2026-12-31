import ChargeLimit.IntrinsicNumerical

/-! Comparing different regulator sequences on two prescribed
open patches. A separate subsequence for each tested difference
is allowed. Convergence for each of the two realizations is used. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Intrinsic
open Physical Ordered Tubes Born
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested nested_iff nested_of_limits Track)
variable {k : ℕ} {D E : Data} {L K : Regulators} {B : TestFamily} {P : Patch k}
variable {z y w : ℂ} {F G : Data → ℂ}

def SamePatch (P : Patch k) (L K : Regulators) :=
  ∀ (l : Fin k → Paper.Field) (i : Reconstruction.Index) (ε : ℝ), 0 < ε →
    ∃ᶠ n in atTop, ‖L.correlation l (P.test i) n - K.correlation l (P.test i) n‖ < ε

lemma SamePatch.agrees (h : SamePatch P L K) (hl : BoundedLimit L)
    (hk : BoundedLimit K) : Agrees L.table K.table k := by
  apply P.determines (envelope_of_spectral hl.regular hl.tests.1)
    (envelope_of_spectral hk.regular hk.tests.1)
  intro l
  funext i
  have ht := ((hl.converges.limit l _ (P.location i).1).sub
    (hk.converges.limit l _ (P.location i).1)).norm
  by_contra he
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  obtain ⟨n,hn,hs⟩ := ((h l i _ (half_pos hp)).and_eventually
    (ht.eventually (lt_mem_nhds (half_lt_self hp)))).exists
  exact hn.not_ge hs.le

theorem identify_patches {u v t : ℂ} (h : ChargedLaw L z y w Interacting)
    (g : ChargedLaw K u v t Interacting) {U : Patch 2} {V : Patch 3}
    (he : SamePatch U L K) (hh : SamePatch V L K) :
    ∃! p : ℂ, ‖p‖ = 1 ∧ u = p * z ∧ v = p * y ∧ t = p * w :=
  identify h g (he.agrees (bounded h) (bounded g)) (hh.agrees (bounded h) (bounded g))

end ChargeLimit.Intrinsic
