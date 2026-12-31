import ChargeLimit.ProductSequence
import ChargeLimit.ObservationCodes

/-! Countable separated probes. A uniform jet estimate is needed
on the chosen products themselves. It is not tested on non-product
functions or on linear combinations of the probes. -/
noncomputable section
open Paper MeasureTheory Filter Set SchwartzKernel
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ}

def pieces (k n : ℕ) : Set ↥(localTests k n) :=
  {p | ∃ f, Mask f ∧ p.val = packetTest f}

lemma pieces_separable (k n : ℕ) : ∃ s : Set ↥(pieces k n), s.Countable ∧ Dense s := by
  letI := Observation.local_second k n
  exact TopologicalSpace.exists_countable_dense _

def chosen (k n : ℕ) := (pieces_separable k n).choose

lemma chosen_countable (k n : ℕ) : (chosen k n).Countable :=
  (pieces_separable k n).choose_spec.1

lemma chosen_dense (k n : ℕ) : Dense (chosen k n) := (pieces_separable k n).choose_spec.2

variable {L : Regulators} {D D' : Data} {n : ℕ}

def PieceBound (L : Regulators) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (n : ℕ), ∃ (J : Jets) (M : ℕ), ∀ p ∈ chosen k n,
    ∀ m, ‖L.correlation l p.val.val m‖ ≤ bill J M p.val

def PieceCauchy (L : Regulators) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (n : ℕ), ∀ p ∈ chosen k n, CauchySeq (L.correlation l p.val.val)

def SamePieces (D D' : Data) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (n : ℕ), ∀ p ∈ chosen k n, D.get l p.val.val = D'.get l p.val.val

theorem piece_bound_iff : PieceBound L ↔ L.Bounded := by
  constructor
  · intro h
    apply products_bounded.mp
    intro k l f hf
    obtain ⟨n,hn⟩ := order_iff_local.mp hf.ordered
    let p : ↥(pieces k n) := ⟨⟨packetTest f,hn⟩,f,hf,rfl⟩
    obtain ⟨J,M,hM⟩ := h l n
    refine ⟨bill J M p.val,fun m => ?_⟩
    have he : IsClosed {q : ↥(pieces k n) | ‖L.restrict l n m q.val‖ ≤ bill J M q.val} :=
      isClosed_le ((L.restrict l n m).continuous.norm.comp continuous_subtype_val)
        ((bill_continuous J M).comp continuous_subtype_val)
    have hv : chosen k n ⊆ {q : ↥(pieces k n) | ‖L.restrict l n m q.val‖ ≤ bill J M q.val} := by
      intro q hq
      rw [Set.mem_setOf_eq,L.restrict_apply]
      exact hM q hq m
    have hp : ‖L.restrict l n m p.val‖ ≤ bill J M p.val :=
      closure_minimal hv he (chosen_dense k n p)
    rw [L.restrict_apply] at hp
    exact hp
  intro h k l n
  obtain ⟨J,M,hM⟩ := ((L.bounds_iff.mp h) l n).extend
  exact ⟨J,M,fun p _ => hM p.val⟩

lemma near_piece (h : PieceBound L) (l : Fin k → Paper.Field) (p : ↥(pieces k n))
    (ε : ℝ) (he : 0 < ε) :
    ∃ q ∈ chosen k n, ∀ m, dist (L.correlation l p.val.val m)
      (L.correlation l q.val.val m) < ε := by
  obtain ⟨J,M,hM⟩ := ((L.bounds_iff.mp (piece_bound_iff.mp h)) l n).extend
  have hc : Continuous fun q : ↥(pieces k n) => bill J M (p.val-q.val) :=
    (bill_continuous J M).comp (continuous_const.sub continuous_subtype_val)
  have ht := hc.continuousAt (x:=p) |>.eventually (gt_mem_nhds
    (show bill J M (p.val-p.val) < ε by simpa using he))
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp (chosen_dense k n p) _ ht
  refine ⟨q,hq',fun m => ?_⟩
  change dist (L.restrict l n m p.val) (L.restrict l n m q.val) < ε
  rw [dist_eq_norm,← map_sub]
  exact (hM _ m).trans_lt hq

theorem piece_convergence : L.Scaling ∧ PieceBound L ∧ PieceCauchy L ↔ L.Converges := by
  refine ⟨?_,fun h => ⟨h.scaling,piece_bound_iff.mpr h.bounded,
    fun l _ p _ => h.cauchy l _ (local_order p.val)⟩⟩
  rintro ⟨hs,hb,hc⟩
  apply products_converge.mp
  refine ⟨hs,?_⟩
  intro k l f hf
  obtain ⟨n,hn⟩ := order_iff_local.mp hf.ordered
  let p : ↥(pieces k n) := ⟨⟨packetTest f,hn⟩,f,hf,rfl⟩
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨q,hq,h⟩ := near_piece hb l p (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc l n q hq) (ε/3) (by positivity)
  refine ⟨N,fun a ha b hb' => ?_⟩
  change dist (L.correlation l p.val.val a) (L.correlation l p.val.val b) < ε
  apply (dist_triangle4 _ (L.correlation l q.val.val a) (L.correlation l q.val.val b) _).trans_lt
  have h' := h b
  rw [dist_comm] at h'
  linarith [h a,hN a ha b hb']

theorem same_pieces_iff (h : LocalLinear D) (h' : LocalLinear D') :
    SamePieces D D' ↔ ∀ k, Agrees D D' k := by
  refine ⟨fun hs k l => BoxReads.all ?_ h h',fun he _ l _ p _ => he _ l _ (local_order p.val)⟩
  intro f hf
  obtain ⟨n,hn⟩ := order_iff_local.mp hf.ordered
  let p : ↥(pieces k n) := ⟨⟨packetTest f,hn⟩,f,hf,rfl⟩
  obtain ⟨F,hF⟩ := h l n
  obtain ⟨G,hG⟩ := h' l n
  have he : IsClosed {q : ↥(pieces k n) | F q.val = G q.val} :=
    isClosed_eq (F.continuous.comp continuous_subtype_val)
      (G.continuous.comp continuous_subtype_val)
  have hc : chosen k n ⊆ {q | F q.val = G q.val} := fun q hq =>
    (hF q.val).symm.trans ((hs l n q hq).trans (hG q.val))
  exact (hF p.val).trans ((closure_minimal hc he ((chosen_dense k n) p)).trans (hG p.val).symm)

end ChargeLimit.Heat
