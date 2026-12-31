import ChargeLimit.CauchyColumns

/-! In the presence of the asymptotic estimate, convergence can
be tested on mollifiers around countably many centres in just
one open patch per order, even along sparse shrinking widths. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {L : Regulators} {l : Fin k → Paper.Field}

structure Patch (k : ℕ) where
  region : Set (Points k)
  isOpen : IsOpen region
  center : ℕ → ↥(region ∩ chamber k)
  dense : DenseRange center

theorem patch_exists {U : Set (Points k)} (hU : IsOpen U) (hne : (U ∩ chamber k).Nonempty) :
    ∃ P : Patch k, P.region = U := by
  haveI : Nonempty ↥(U ∩ chamber k) := hne.to_subtype
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq ↥(U ∩ chamber k)
  exact ⟨⟨U,hU,q,hq⟩,rfl⟩

def SparseAt (P : Patch k) (L : Regulators) (l : Fin k → Paper.Field) : Prop :=
  ∀ i, ∃ᶠ n in atTop, CauchySeq (L.correlation l (pointTest (P.center i).val n))

lemma Patch.sparse_zero (P : Patch k) (l : Fin k → Paper.Field)
    {F : Functional k} (hr : Restricted F)
    (h : ∀ i, ∃ᶠ n in atTop, project l (continuation F) (pointTest (P.center i).val n) = 0) :
    F = 0 := by
  have hc : Continuous (fun w : ↥(P.region ∩ chamber k) => continuation F (euclidean w.val)) :=
    hr.holomorphic.continuousOn.comp_continuous (euclidean_cont.comp continuous_subtype_val)
      fun w => (chamber_iff _).mp w.property.2
  apply open_zero l P.isOpen ⟨_,(P.center 0).property⟩ hr
  intro x hx
  suffices ∀ y : ↥(P.region ∩ chamber k), continuation F (euclidean y.val) = 0 from this ⟨x,hx⟩
  intro y
  exact P.dense.induction_on y (isClosed_eq hc (continuous_const (y:=0)))
    fun i => sample_zero l hr (P.center i).property.2 (h i)

lemma SparseAt.dense {P : Patch k} (h : SparseAt P L l) :
    Dense (stable L l : Set 𝓢(Bundle k,ℂ)) := by
  intro φ
  apply closure_of_duals (stable L l)
  intro F hF
  suffices F = 0 by rw [this]; rfl
  apply P.sparse_zero l (stable_restricted hF)
  intro i
  exact ((h i).and_eventually (pointTest_ordered (P.center i).property.2)).mono fun _ hn =>
    stable_vanish hF _ hn.2 hn.1

def Sparse (P : ∀ k, Patch k) (L : Regulators) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field), SparseAt (P k) L l

theorem Sparse.converges {P : ∀ k, Patch k} (h : Sparse P L) (hs : L.Scaling)
    (ha : Asymptotic L) : L.Converges := by
  refine ⟨hs.cutoff,hs.positive,hs.spacing,hs.period,hs.coupling,hs.parity,?_⟩
  intro k l f hf
  exact cauchy_columns ha (h l).dense (Submodule.subset_span (Column.ordered f hf))

theorem sparse_iff (P : ∀ k, Patch k) :
    L.Scaling ∧ Asymptotic L ∧ Sparse P L ↔ L.Converges ∧ Envelope L.table := by
  constructor
  · rintro ⟨hs,ha,h⟩
    have hc := h.converges hs ha
    exact ⟨hc,ha.envelope hc⟩
  rintro ⟨hc,he⟩
  exact ⟨hc.scaling,(asymptotic_iff hc).mpr he,fun {k} l i =>
    (pointTest_ordered ((P k).center i).property.2).frequently.mono fun _ hn => hc.cauchy l _ hn⟩

end ChargeLimit.Reconstruction
