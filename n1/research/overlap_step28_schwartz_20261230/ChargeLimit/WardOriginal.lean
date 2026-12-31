import ChargeLimit.WardAgreement
import ChargeLimit.WardCharacter

/-! A sufficient test on the unmodified article measure.
Here the source is the integrated breaking, prior to any limit.
The number of external letters is one. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent)
open Physical.Frames (coefficient block kernel expand)
variable {z y : ℂ} {α : Fin 4}
open Physical (TestFamily conserved supported)
variable {D : Data} {A : ℕ → Coefficients}

def Vanishes (L : Regulators) (hc : IsCutoff L.c) (A : ℕ → Coefficients) :=
  ∀ α : Fin 4, α = 0 ∨ α = 2 → ∀ a : Paper.Field, ∀ g : 𝓢(Points 2,ℂ), TimeOrdered g →
    Tendsto (breakingSequence L hc A α (first a) g) atTop (𝓝 0)

def TwoPoint (D : Data) (z y : ℂ) :=
  ∀ α : Fin 4, α = 0 ∨ α = 2 → ∀ a : Paper.Field, ∀ g : 𝓢(Points 2,ℂ), TimeOrdered g →
    divergenceTest D (euclideanRows z y) α (first a) g = 0

theorem original_iff (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (ha : Approaches A (euclideanRows z y)) :
    Vanishes L hl.cutoff A ↔ TwoPoint D z y := by
  unfold Vanishes TwoPoint
  exact forall_congr' fun α => forall_congr' fun _ => forall_congr' fun a =>
    forall_congr' fun _ => forall_congr' fun hg => breaking_iff hl ht ha α (first a) hg

theorem no_divergence (h : TwoPoint (sector T) z y) (W : IsWightman T) (B : TestFamily) :
    conserved T z y := by
  apply (character B W z y).mp
  intro n f α hα
  have he (a : Paper.Field) {g : Test} (hg : HasCompactSupport (⇑g)) :
      amplitude (sector T) z y α a hg (supported.compact (B.inside n f.property)) = 0 := by
    let u := trial hg (supported.compact (B.inside n f.property))
    rw [amplitude,evaluated _ _ _ _ W,boundary _ _ _ _ W,mul_zero]
    intro m r
    rw [wick_current]
    exact h α hα a _ (u.ordered m r)
  simp only [square,pairing,he,mul_zero,Finset.sum_const_zero]

theorem from_original (hl : L.Scaling) (ht : ConvergesAt L (sector T) 2)
    (ha : Approaches A (euclideanRows z y)) (hv : Vanishes L hl.cutoff A)
    (W : IsWightman T) : conserved T z y :=
  no_divergence ((original_iff hl ht ha).mp hv) W (Classical.choice Physical.test_family_exists)

end ChargeLimit.LatticeWard
