import SeedBudget.Slots

/-! The numerical and derivative counts follow from one witness argument for the full and owner-restricted rosters. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open NativeSchwartz ActualSeedOwnerCardinality851 ActualGeneratedOwnerModulus851
variable {Y Seed I : Type} [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed]
    {sites : Seed → Finset Y} {r : ℝ} {h k : ℕ}

def price (h k : ℕ) (r : ℝ) := (k:ℝ)*h*(1000*r+1)^4

variable (hv : volume Y) (hr : 0 ≤ r) (hs : ∀ i, (sites i).card ≤ h)

omit [Fintype Seed] in
include hv hr hs in
theorem charge {Q : Finset I} {anchors : I → Finset Y} (ha : slots Q anchors k)
    (s : Finset Seed) (q : Finset I)
    (hw : ∀ i ∈ q, i ∈ Q ∧ ∃ x ∈ region sites r s, x ∈ anchors i) :
    (q.card : ℝ) ≤ price h k r * s.card := by
  refine (counted ha _ _ hw).trans ?_
  refine (mul_le_mul_of_nonneg_left (region_bound hv hr hs s) (Nat.cast_nonneg k)).trans ?_
  unfold price
  exact le_of_eq (by ring)

omit [Fintype Seed] in
include hr in
theorem witnessed (s : Finset Seed) (kind : I → OriginalShortMandatoryKind851)
    (anchors : I → Finset Y) (i : I) (j : Seed) (hj : j ∈ s)
    (he : originalFullMandatoryNear851 sites r kind anchors i j) :
    ∃ x ∈ region sites r s, x ∈ anchors i := by
  obtain ⟨x,hx,y,hy,hxy⟩ := he
  refine ⟨x,(in_region _ _).mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,?_⟩⟩,hx⟩
  exact hxy.trans (mul_le_mul_of_nonneg_right
    ((originalShortMandatoryRadius851 _).2.trans (by norm_num)) hr)

include hv hr hs in
theorem frozen (o : originalFullSeedComponent851 sites r) {fr : Finset I} {site : I → Y}
    (ha : slots fr (fun i => {site i}) k) :
    ((generatedFrozenRows sites r o fr site).card : ℝ) ≤
      price h k r * nativeOwnerCount sites r o := by
  apply charge hv hr hs ha (nativeOwnerSeeds sites r o)
  classical
  intro i hi
  obtain ⟨hfr,j,hj,he⟩ := Finset.mem_filter.mp hi
  exact ⟨hfr,site i,(in_region _ _).mpr ⟨j,(nativeOwnerMembership _ _ _ _).mpr hj,he⟩,
    Finset.mem_singleton_self _⟩

variable [Fintype I] {anchors : I → Finset Y}
include hv hr hs in
theorem queries (o : originalFullSeedComponent851 sites r)
    (kind : I → OriginalShortMandatoryKind851) (ha : slots Finset.univ anchors k) :
    ((originalFullMandatoryQueries851 sites r kind anchors o).card : ℝ) ≤
      price h k r * nativeOwnerCount sites r o := by
  apply charge hv hr hs ha (nativeOwnerSeeds sites r o)
  classical
  intro i hi
  obtain ⟨j,hj,he⟩ := (originalFullMandatoryQueryMem851 _ _ _ _ _ _).mp hi
  exact ⟨Finset.mem_univ _,witnessed hr _ _ _ _ _ ((nativeOwnerMembership _ _ _ _).mpr hj) he⟩

include hv hr hs in
theorem complete (kind : I → OriginalShortMandatoryKind851) (ha : slots Finset.univ anchors k) :
    ((originalFullMandatoryAll851 sites r kind anchors).card : ℝ) ≤
      price h k r * Fintype.card Seed := by
  rw [← Finset.card_univ]
  apply charge hv hr hs ha Finset.univ
  classical
  intro i hi
  obtain ⟨j,he⟩ := (Finset.mem_filter.mp hi).2
  exact ⟨Finset.mem_univ _,witnessed hr _ _ _ _ _ (Finset.mem_univ j) he⟩

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.price
#print axioms XuGap.SeedBudget.charge
#print axioms XuGap.SeedBudget.witnessed
#print axioms XuGap.SeedBudget.frozen
#print axioms XuGap.SeedBudget.queries
#print axioms XuGap.SeedBudget.complete
