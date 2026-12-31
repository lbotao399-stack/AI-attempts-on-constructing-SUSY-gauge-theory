import ChargeLimit.WardHierarchy

/-! The averaged two-point condition recovers all ordered
divergence identities. Higher orders only require the given
integrability and mean for their own ordered readings. -/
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

lemma atSlot_mean (hm : Averages P R D k) (C : Coefficients)
    (α : Fin 4) (l : Fin k → Paper.Field) (j : Fin k) (hq : TimeOrdered q) :
    Mean P (atSlot D C α l j q) (fun s => atSlot (sector (R s)) C α l j q) := by
  have he (μ : Fin 4) (b : Paper.Field) :
      Mean P (D.get (Function.update l j b) (diff (axis j μ) q))
        (fun s => (sector (R s)).get (Function.update l j b) (diff (axis j μ) q)) := by
    obtain ⟨hi,h⟩ := hm (Function.update l j b) _ (diff_supported hq (axis j μ))
    exact ⟨hi,h⟩
  exact means fun μ => means fun b => (he μ b).times (C μ α b)

theorem averaged_hierarchy (hm : Averages P R D k)
    (hw : ∀ᵐ s ∂P, IsWightman (R s)) (hc : ∀ᵐ s ∂P, conserved (R s) z y)
    (α : Fin 4) (l : Fin k → Paper.Field) (j : Fin k) (hq : TimeOrdered q) :
    atSlot D (euclideanRows z y) α l j q = 0 := by
  rw [(atSlot_mean hm _ α l j hq).eq]
  apply integral_eq_zero_of_ae
  filter_upwards [hw,hc] with s W h
  exact hierarchy W h α l j hq

lemma TwoPoint.silent (h : TwoPoint D z y) (B : TestFamily) : Silent B D z y := by
  intro α i
  let w := window B i
  have he (ν : Fin 4) (a : Paper.Field) :
      mixed D z y α.val a (across w.plane (partialTest w.test ν)) w.test = 0 := by
    have hl := (w.early.diff ν).across
    have hh := h α.val α.property a _ (before hl w.early).ordered2
    rw [divergence_mixed _ _ _ _ _ hl.1 w.early.1] at hh
    exact (mul_eq_zero.mp hh).resolve_left (time_ne a)
  change (score D z y α.val w.plane w.test).re = 0
  simp only [score,he,mul_zero,Finset.sum_const_zero,Complex.zero_re]

theorem averaged_iff (hm : Averages P R D 2) (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (z y : ℂ) : TwoPoint D z y ↔ ∀ᵐ s ∂P, conserved (R s) z y := by
  constructor
  · intro h
    obtain ⟨B⟩ := Physical.test_family_exists
    exact (reflected_mean B hm hw z y).mp (h.silent B)
  intro hc α _ a q hq
  rw [← last_slot,averaged_hierarchy hm hw hc α _ _ hq]

theorem original_mean (hl : L.Scaling) (ht : ConvergesAt L D 2)
    (ha : Approaches A (euclideanRows z y)) (hm : Averages P R D 2)
    (hw : ∀ᵐ s ∂P, IsWightman (R s)) :
    Vanishes L hl.cutoff A ↔ ∀ᵐ s ∂P, conserved (R s) z y :=
  (original_iff hl ht ha).trans (averaged_iff hm hw z y)

end ChargeLimit.LatticeWard
