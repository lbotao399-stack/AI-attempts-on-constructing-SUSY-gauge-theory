import ChargeLimit.PacketSamples
import ChargeLimit.HeatReadout

/-! Two equivalent microscopic tests for a given heat carrier.
The first has no separate bound. The second uses a countable
set of product estimates and a countable set of comparisons. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {A : Rows K} {V : Ends K} {L : Regulators} {k n : ℕ}

def Comparison (L : Regulators) (A : Rows K) (V : Ends K) (l : Fin k → Paper.Field)
    (f : Fin k → Test) : Prop :=
  ∃ e, Apart e f ∧ Tendsto (L.correlation l (packetTest f)) atTop
    (𝓝 (∫ t, A.clockRead V e l f t))

structure AllProducts (L : Regulators) (A : Rows K) (V : Ends K) : Prop where
  scaling : L.Scaling
  compare : ∀ {k} (l : Fin k → Paper.Field) (f : Fin k → Test),
    Mask f → Comparison L A V l f

def letters (p : ↥(pieces k n)) := p.property.choose

lemma letters_mask (p : ↥(pieces k n)) : Mask (letters p) := p.property.choose_spec.1

lemma letters_packet (p : ↥(pieces k n)) : p.val.val = packetTest (letters p) :=
  p.property.choose_spec.2

structure ChosenProducts (L : Regulators) (A : Rows K) (V : Ends K) : Prop where
  scaling : L.Scaling
  bound : PieceBound L
  compare : ∀ {k} (l : Fin k → Paper.Field) (n : ℕ), ∀ p ∈ chosen k n,
    Comparison L A V l (letters p)

lemma Comparison.cauchy {l : Fin k → Paper.Field} {f : Fin k → Test}
    (h : Comparison L A V l f) : CauchySeq (L.correlation l (packetTest f)) := by
  obtain ⟨_,_,ht⟩ := h
  exact ht.cauchySeq

theorem all_products_iff :
    AllProducts L A V ↔ L.Converges ∧ Reads L.table A V := by
  constructor
  · intro h
    have hc := products_converge.mp ⟨h.scaling,fun l f hf => (h.compare l f hf).cauchy⟩
    refine ⟨hc,?_⟩
    intro k l f hf
    obtain ⟨e,he,ht⟩ := h.compare l f hf
    exact ⟨e,he,tendsto_nhds_unique (hc.limit _ _ hf.ordered) ht⟩
  rintro ⟨hc,hr⟩
  refine ⟨hc.scaling,?_⟩
  intro k l f hf
  obtain ⟨e,he,ha⟩ := hr l f hf
  exact ⟨e,he,ha ▸ hc.limit _ _ hf.ordered⟩

theorem AllProducts.chosen (h : AllProducts L A V) : ChosenProducts L A V :=
  ⟨h.scaling,piece_bound_iff.mpr (all_products_iff.mp h).1.bounded,
    fun l _ p _ => h.compare l _ (letters_mask p)⟩

theorem ChosenProducts.converges (h : ChosenProducts L A V) : L.Converges := by
  refine piece_convergence.mp ⟨h.scaling,h.bound,?_⟩
  intro k l n p hp
  rw [letters_packet]
  exact (h.compare l n p hp).cauchy

variable [CompleteSpace E]

theorem chosen_products_iff (hv : V.Fixed) :
    ChosenProducts L A V ↔ AllProducts L A V := by
  refine ⟨fun h => ?_,AllProducts.chosen⟩
  have hc := h.converges
  apply all_products_iff.mpr
  refine ⟨hc,(reads_iff hv hc.localLinear).mpr ?_⟩
  apply (same_pieces_iff hc.localLinear (A.localLinear V)).mp
  intro k l n p hp
  obtain ⟨e,he,ht⟩ := h.compare l n p hp
  rw [letters_packet]
  exact (tendsto_nhds_unique (hc.limit l _ (letters_mask p).ordered) ht).trans
    (A.clock_integral hv l (letters_mask p).1 he).2.symm

theorem ChosenProducts.all_orders (h : ChosenProducts L A V) (hv : V.Fixed)
    (l : Fin k → Paper.Field) {φ : 𝓢(Points k,ℂ)} (ho : TimeOrdered φ) :
    Tendsto (L.correlation l φ) atTop (𝓝 ((A.data V).get l φ)) := by
  obtain ⟨hc,hr⟩ := all_products_iff.mp ((chosen_products_iff hv).mp h)
  rw [← hr.agrees hv hc.localLinear k l φ ho]
  exact hc.limit _ _ ho

end ChargeLimit.Heat
