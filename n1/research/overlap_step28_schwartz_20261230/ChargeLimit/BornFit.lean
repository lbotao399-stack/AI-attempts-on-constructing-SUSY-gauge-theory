import ChargeLimit.BornSigned

/-! The same coefficient at every order, with a cutoff-dependent
representative from the two measured columns. Early zero denominators
are immaterial. -/
noncomputable section
open Paper Filter Set
open scoped SchwartzMap Topology
namespace ChargeLimit.Born
open Ordered LatticeWard Tubes
open Physical (partialTest TestFamily dilate)
variable {D : Data} {L : Regulators} {g : Test} {q : 𝓢(Points 2,ℂ)}
variable {z y u v : ℂ} {r : ℕ → ℝ} {c : ℕ → ℂ}
open GNS
variable {A C : ℕ → Coefficients} {G : ℕ → Cube.Normalizer}
variable {a b : ℕ → ℂ}

def adjust (a b : ℕ → ℂ) (n : ℕ) := -a n / b n
def fitted (a b : ℕ → ℂ) (z : ℂ) (n : ℕ) : Coefficients :=
  euclideanRows z (z * adjust a b n)

lemma Columns.bound (h : Columns D q a b) (hq : Witness D q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ < ‖b n‖ := by
  have hp := norm_pos_iff.mpr hq.2
  exact ⟨_,half_pos hp,h.second.norm.eventually (lt_mem_nhds (half_lt_self hp))⟩

lemma Columns.limit (h : Columns D q a b) (hq : Witness D q) :
    Tendsto (adjust a b) atTop (𝓝 (ratio D q)) :=
  h.first.neg.div h.second hq.2

lemma Columns.cancel (h : Columns D q a b) (hq : Witness D q) (z : ℂ) :
    ∀ᶠ n in atTop, z * a n + z * adjust a b n * b n = 0 := by
  filter_upwards [h.second.eventually (eventually_ne_nhds hq.2)] with n hn
  rw [adjust,mul_assoc,div_mul_cancel₀ _ hn,mul_neg,add_neg_cancel]

lemma Columns.approaches (h : Columns D q a b) (hq : Witness D q) (z : ℂ) :
    Approaches (fitted a b z) (euclideanRows z (z * ratio D q)) := by
  intro μ α d
  unfold fitted
  simp_rw [Clover.split_euclidean z]
  exact tendsto_const_nhds.add (((h.limit hq).const_mul z).mul_const _)

theorem Columns.selection (h : Columns L.table q a b) (hq : Witness L.table q)
    (hl : BoundedLimit L) (B : TestFamily) (z : ℂ) :
    Small B L hl.converges.cutoff (fitted a b z) ↔ ∃ y, Quiet B L z y := by
  rw [word_test B hl (h.approaches hq z),← quiet_iff B hl]
  refine ⟨fun hh => ⟨_,hh⟩,?_⟩
  rintro ⟨y,hy⟩
  rwa [← hq.rigid hl hy]

theorem Columns.all_orders (h : Columns L.table q a b) (hq : Witness L.table q)
    (hl : BoundedLimit L) (B : TestFamily)
    (hc : Approaches C (euclideanRows z (z * ratio L.table q))) :
    Small B L hl.converges.cutoff (fitted a b z) ↔ Restored L hl.converges.cutoff C :=
  recover B hl (h.approaches hq z) hc

end ChargeLimit.Born
