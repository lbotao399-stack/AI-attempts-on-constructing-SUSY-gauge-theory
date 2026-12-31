import ChargeLimit.WardAll
import ChargeLimit.WardLaw

/-! One control test for the full separated breaking hierarchy,
in the original normalization and with the same limiting current
for every order. No rate of convergence or joint domination. -/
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

lemma divergence_at (D : Data) (z y : ℂ) (α : Fin 4) (j : Fin (k+1))
    (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ)) :
    divergenceAt D (euclideanRows z y) α j l g =
      trail j l * atSlot D (euclideanRows z y) α (place j (.bilinear true) l) j g := by
  simp only [divergenceAt,signedRow,atSlot,Finset.mul_sum,place_change]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun b _ => ?_
  cases b with
  | bilinear u => simp [euclideanRows]
  | strength ρ σ s =>
    rw [cross,Physical.parity,if_pos rfl,mul_comm _ (trail j l),mul_assoc]

def Restored (L : Regulators) (hc : IsCutoff L.c) (A : ℕ → Coefficients) :=
  ∀ {k : ℕ} (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (q : 𝓢(Points (k+1),ℂ)), TimeOrdered q →
      Tendsto (sequenceAt L hc A α j l q) atTop (𝓝 0)

theorem higher (hl : L.Scaling) (ht : ConvergesAt L D (k+1))
    (ha : Approaches A (euclideanRows z y)) (hm : Averages P R D (k+1))
    (hw : ∀ᵐ s ∂P, IsWightman (R s)) (hc : ∀ᵐ s ∂P, conserved (R s) z y)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) {q : 𝓢(Points (k+1),ℂ)} (hq : TimeOrdered q) :
    Tendsto (sequenceAt L hl.cutoff A α j l q) atTop (𝓝 0) := by
  have he := breaking_at hl ht ha α j l hq
  rw [divergence_at,averaged_hierarchy hm hw hc α _ _ hq,mul_zero] at he
  exact he

theorem law_iff (h : SignedLimits L P (fun s => sector (R s)))
    (hw : ∀ᵐ s ∂P, IsWightman (R s)) (ha : Approaches A (euclideanRows z y)) :
    Restored L h.cutoff A ↔ ∀ᵐ s ∂P, conserved (R s) z y := by
  have ht := h.converges
  have hm (r : ℕ) : Averages P R L.table r := by
    intro m u hu
    obtain ⟨hi,hv⟩ := h.limits m u hu
    exact ⟨hi,tendsto_nhds_unique (ht.limit m u hu) hv⟩
  constructor
  · intro hf
    apply (original_mean ht.scaling (at_order ht 2) ha (hm 2) hw).mp
    exact fun α _ a q hq => hf α (Fin.last 1) (first a) q hq
  exact fun hc _ α j l _ hq => higher ht.scaling (at_order ht _) ha (hm _) hw hc α j l hq

theorem all_orders (B : TestFamily) (h : SignedLimits L P (fun s => sector (R s)))
    (hw : ∀ᵐ s ∂P, IsWightman (R s))
    (ha : Approaches A (euclideanRows z y)) {C : ℕ → Coefficients}
    (hc : Approaches C (euclideanRows z y)) :
    Small B L h.cutoff A ↔ Restored L h.cutoff C := by
  have hm : Averages P R L.table 2 := by
    intro m u hu
    obtain ⟨hi,hv⟩ := h.limits m u hu
    exact ⟨hi,tendsto_nhds_unique (h.converges.limit m u hu) hv⟩
  exact (test_iff B h.converges.scaling (at_order h.converges 2) ha hm hw).trans
    (law_iff h hw hc).symm

theorem recover (B : TestFamily) (h : BoundedLimit L)
    (ha : Approaches A (euclideanRows z y)) {C : ℕ → Coefficients}
    (hc : Approaches C (euclideanRows z y)) :
    Small B L h.converges.cutoff A ↔ Restored L h.converges.cutoff C := by
  obtain ⟨S,_,P,D,g,hb,hs,_⟩ := h.law
  obtain ⟨R,hl,_,hw⟩ := g.representatives IsWightman hb
    (hs.mono fun _ t => ⟨t.model,t.wightman t.energy,t.agrees⟩)
  exact all_orders B hl (Eventually.of_forall hw) ha hc

end ChargeLimit.LatticeWard
