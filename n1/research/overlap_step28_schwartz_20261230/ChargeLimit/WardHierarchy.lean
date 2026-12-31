import ChargeLimit.WardCut
import ChargeLimit.WardFunctional

/-! Necessity at every order and every position, for arbitrary
joint tests. The continuum argument preserves the ordering of
the spectators on both sides of the inserted current. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
variable {A : ℕ → Coefficients}
open GNS
open Physical (Word vec product product_append)
variable {l : Fin k → Paper.Field} {u : Fin k → Test} {q : 𝓢(Points k,ℂ)}

lemma slot_limit (W : IsWightman T) (z y : ℂ) (α μ : Fin 4)
    (l : Fin k → Paper.Field) (j : Fin k) (b : Paper.Field)
    (hu : ∀ i, HasCompactSupport (⇑(u i))) (ho : TimeOrdered (packetTest u)) :
    Tendsto (fun n => euclideanRows z y μ α b * factor (Function.update l j b) *
      vacuumNumber (kin W) (cutWord (Function.update l j b) (varied_compact hu j μ) n))
      atTop (𝓝 (euclideanRows z y μ α b * (sector T).get (Function.update l j b)
        (diff (axis j μ) (packetTest u)))) := by
  have hd := diff_supported ho (axis j μ)
  rw [varied_gradient hu] at hd ⊢
  have ht := (phase_limit W (l:=Function.update l j b) (varied_compact hu j μ) hd).const_mul
    (euclideanRows z y μ α b * factor (Function.update l j b))
  rw [mul_assoc,mul_div_cancel₀ _ (factor_ne _)] at ht
  exact ht

lemma packet_zero (W : IsWightman T) (hc : conserved T z y) (α : Fin 4)
    (l : Fin k → Paper.Field) (j : Fin k)
    (hu : ∀ i, HasCompactSupport (⇑(u i))) (ho : TimeOrdered (packetTest u)) :
    atSlot (sector T) (euclideanRows z y) α l j (packetTest u) = 0 := by
  have ht := tendsto_finsetSum Finset.univ fun μ _ =>
    tendsto_finsetSum Finset.univ fun b _ => slot_limit W z y α μ l j b hu ho
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n =>
    (cut_sum W hc α l j hu n).symm)

theorem hierarchy (W : IsWightman T) (hc : conserved T z y) (α : Fin 4)
    (l : Fin k → Paper.Field) (j : Fin k) (hq : TimeOrdered q) :
    atSlot (sector T) (euclideanRows z y) α l j q = 0 := by
  have hd : WightmanData (sector T) := numbers_of_sector W (fun _ _ _ _ => rfl)
  exact joint_zero hd.regular.localLinear _ α l j
    (fun _ hu => packet_zero W hc α l j hu.1 hu.ordered) q hq

theorem two_point_iff (W : IsWightman T) (z y : ℂ) :
    TwoPoint (sector T) z y ↔ conserved T z y := by
  refine ⟨fun h => no_divergence h W (Classical.choice Physical.test_family_exists),?_⟩
  intro h α _ a q hq
  rw [← last_slot,hierarchy W h α _ _ hq]

end ChargeLimit.LatticeWard
