import SectorGap.PeriodBaire
import SectorGap.PeriodSamples
import LatticeDag.Witness.Tests

/-!
# Bounds on support boxes from bounds for fixed words

The inner estimate has its own set of seminorms at each period. The
outer estimate has one common finite set, after fixing the supports.
Only the latter has to pass through the limit of the periods.
-/

noncomputable section
namespace SectorGap.PeriodBaire
open Filter Topology Function GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Split LatticeDag.Xi
open scoped Uniformity

variable {P : Programme} {X : Auxiliary P}

/-- A single fixed finite word at a time. Both indices may depend
on its tests. The inner cutoff may also depend on the outer period. -/
def Fixed (X : Auxiliary P) : Prop :=
  ∀ l : Word Label, SepP X.d (tests l) →
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.corr i N l‖ ≤ C

/-- Compare LatticeDag.Split.Bound. The two seminorms may differ. -/
def Boxes (Λ : Fam) {k : ℕ} (V : Fin k → Label) (K : Fin k → Set E4) : Prop :=
  ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ A ∧ ∀ᶠ i in atTop,
    (∀ f, InBox K f → ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ‖Λ i N k V f‖ ≤ A * semi s f + η) ∧
    ∃ (C : ℝ) (t : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ f, InBox K f → ‖Λ i N k V f‖ ≤ C * semi t f

theorem Boxes.sub {Λ : Fam} {k : ℕ} {V : Fin k → Label} {K : Fin k → Set E4}
    (h : Boxes Λ V K) {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e) :
    Boxes (fun i N => Λ (q i) (e N)) V K := by
  obtain ⟨A, s, hA, h⟩ := h
  refine ⟨A, s, hA, (hq.tendsto_atTop.eventually h).mono fun _ ⟨h1, C, t, hC, h2⟩ =>
    ⟨fun f hf η hη => he.tendsto_atTop.eventually (h1 f hf η hη), C, t, hC,
    he.tendsto_atTop.eventually h2⟩⟩

/-- The common estimate is from the finite pattern lemma. The fixed
period estimate uses ChargeWitness.baire exactly in its original form. -/
theorem boxes (h : Fixed X) {k : ℕ} (V : Fin k → Label) {K : Fin k → Set E4}
    (hK : ∀ j, IsCompact (K j))
    (hS : ∀ f : Fin k → Test, InBox K f → SepP X.d (List.ofFn f)) :
    Boxes (famP X) V K := by
  let D := fun j => ChargeWitness.supp (K j)
  let F := fun i N => word X i N V
  have cl : ∀ j, IsClosed (D j : Set Test) := fun j => ChargeWitness.supp_closed _
  have cont : ∀ i N, Continuous (F i N) := fun i N => continuous_word X i N V
  have mem (j) (f : Test) : f ∈ D j ↔ tsupport f ⊆ K j := ChargeWitness.supp_iff (hK j).isClosed f
  have pt : ∀ f : Fin k → Test, (∀ j, f j ∈ D j) →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N f‖ ≤ C := by
    intro f hf
    refine h (List.ofFn fun j => (V j, f j)) ?_
    rw [tests, List.map_ofFn]
    exact hS f fun j => (mem j _).mp (hf j)
  obtain ⟨U, hU, M, hM, outer⟩ := uniform D cl F cont pt
  have inner := ChargeWitness.baire D cl F cont (fun f hf => by
    obtain ⟨C, hC⟩ := pt f hf
    exact hC.mono fun _ hi => ⟨C, hi⟩)
  obtain ⟨s, δ, δ0, hs⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 U).1 hU
  refine ⟨(δ⁻¹) ^ k * M, s, mul_nonneg (pow_nonneg (inv_nonneg.2 δ0.le) _) hM, ?_⟩
  filter_upwards [outer, inner] with i oi ii
  constructor
  · intro f hf
    exact scale_eventually D (F i) (s.sup (schwartzSeminormFamily ℂ E4 ℂ)) δ0
      (fun g hg => oi g fun j => ⟨(hg j).1, hs (by
        rw [Seminorm.mem_ball, sub_zero]; exact (hg j).2)⟩)
      f fun j => (mem j _).mpr (hf j)
  · obtain ⟨W, hW, B, hB⟩ := ii
    obtain ⟨t, r, hr, ht⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 W).1 hW
    refine ⟨(r⁻¹) ^ k * max B 0, t, mul_nonneg (pow_nonneg (inv_nonneg.2 hr.le) _) (le_max_right _ _), ?_⟩
    filter_upwards [hB] with N hN f hf
    exact ChargeWitness.scale D (F i N) (t.sup (schwartzSeminormFamily ℂ E4 ℂ)) hr
      (fun g hg => (hN g fun j => ⟨(hg j).1, ht (by
        rw [Seminorm.mem_ball, sub_zero]; exact (hg j).2)⟩).trans (le_max_left _ _))
      f fun j => (mem j _).mpr (hf j)

theorem separated (h : Fixed X) {k : ℕ} (V : Fin k → Label) {K : Fin k → Set E4}
    (hK : ∀ j, IsCompact (K j)) (hO : ∀ j, K j ⊆ cube X.d)
    (hW : ∀ i j, i < j → K i ×ˢ K j ⊆ {p : E4 × E4 | Apart X.d p.1 p.2}) :
    Boxes (famP X) V K := by
  exact boxes h V hK fun f hf => (sepP_ofFn f).2 ⟨fun j =>
    (hK j).of_isClosed_subset (isClosed_tsupport _) (hf j),
    fun j => (hf j).trans (hO j), fun i j l => (Set.prod_mono (hf i) (hf j)).trans (hW i j l)⟩

#print axioms SectorGap.PeriodBaire.Boxes.sub
#print axioms SectorGap.PeriodBaire.boxes
#print axioms SectorGap.PeriodBaire.separated
end SectorGap.PeriodBaire
