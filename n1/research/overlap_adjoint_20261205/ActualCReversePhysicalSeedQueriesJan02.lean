import ActualFreshCShortPhysicalSelectorJan02
import ActualCorrectedPaddedStencilJan02

/-! Source-only exact reverse incidence of the actual possible physical
seed labels for any complete pregraph site query. This uses the physical
lane's literal possible seed geometry, and the original actual chosen
seed type. It reads positive and negative selection bits of the same
actual stage; not a new seed draw or numerical raw-U operand. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualFiniteSU2OverlapU01

variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
variable {F B C K Flag : Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][Fintype Flag]
  [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K][DecidableEq Flag]
variable (X : Input (n:=N.val) (m:=M.val) (F:=F) (B:=B) (C:=C) (K:=K))
variable (L : ℕ) (flag : Flag → NativeSite M.val)
local notation "RawSeed" => F ⊕ (B ⊕ Flag)
local notation "Y" => NativeSite M.val

/-- Every original POSSIBLE physical fine/noise/flag seed label whose
true incident sites touch this complete site query. Keep every negative
answer too, rather than enumerating only the actually selected seeds. -/
def actualCReverseSeedLabels (query : Finset Y) : Finset RawSeed := by
  classical
  exact Finset.univ.filter (fun s => ¬ Disjoint
    (actualCorrectedPossibleSeedSitesJan02 X L flag s) query)

theorem actualCReverseSeedLabels_mem (query : Finset Y) (s : RawSeed) :
    s∈actualCReverseSeedLabels X L flag query ↔
      ∃ y∈actualCorrectedPossibleSeedSitesJan02 X L flag s, y∈query := by
  classical
  constructor
  · intro hs
    have h := (Finset.mem_filter.mp hs).2
    by_contra hn
    apply h
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact hn ⟨y,hy,hy'⟩
  · rintro ⟨y,hy,hy'⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hd
    exact Finset.disjoint_left.mp hd hy hy'

theorem actualCReverseSeedLabels_mono {P Q : Finset Y} (h : P⊆Q) :
    actualCReverseSeedLabels X L flag P⊆actualCReverseSeedLabels X L flag Q := by
  intro s hs
  obtain ⟨y,hy,hyP⟩ := (actualCReverseSeedLabels_mem X L flag P s).mp hs
  exact (actualCReverseSeedLabels_mem X L flag Q s).mpr ⟨y,hy,h hyP⟩

variable (Sf : Finset F) (Sn : Finset B) (Bad : Finset Flag)
local notation "Chosen" => actualChosenSeeds Sf Sn Bad
local notation "sites" => generatedSeedSites X L flag Sf Sn Bad

/-- Exact definition equality on the actual selected typed seed, using
its ORIGINAL raw label (not a new synthetic owner). -/
theorem actualCReverseSelectedSites (s : Chosen) :
    sites s = actualCorrectedPossibleSeedSitesJan02 X L flag s.val := rfl

/-- A tested site set meets the original selected seed union iff one
of its literal possible reverse query labels was selected. -/
theorem actualCReverseSelectedHit (query : Finset Y) :
    ¬ Disjoint query (actualOldWholeSiteActualSeedSites432 sites) ↔
    ∃ s∈actualCReverseSeedLabels X L flag query, s∈Chosen := by
  classical
  constructor
  · intro h
    have hh : ∃ y∈query, y∈actualOldWholeSiteActualSeedSites432 sites := by
      by_contra hn
      apply h
      rw [Finset.disjoint_left]
      intro y hy hy'
      exact hn ⟨y,hy,hy'⟩
    obtain ⟨y,hy,hy'⟩ := hh
    unfold actualOldWholeSiteActualSeedSites432 at hy'
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hy'
    refine ⟨s.val,(actualCReverseSeedLabels_mem X L flag query s.val).mpr ?_,s.property⟩
    exact ⟨y,by simpa [actualCReverseSelectedSites X L flag Sf Sn Bad s] using hs,hy⟩
  · rintro ⟨s,hs,hsel⟩ hd
    obtain ⟨y,hy,hy'⟩ := (actualCReverseSeedLabels_mem X L flag query s).mp hs
    let t : Chosen := ⟨s,hsel⟩
    have hY : y∈sites t := by
      rw [actualCReverseSelectedSites X L flag Sf Sn Bad t]
      exact hy
    have hU : y∈actualOldWholeSiteActualSeedSites432 sites := by
      unfold actualOldWholeSiteActualSeedSites432
      exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hY⟩
    exact Finset.disjoint_left.mp hd hy' hU

variable (Sf' : Finset F) (Sn' : Finset B) (Bad' : Finset Flag)
local notation "Chosen'" => actualChosenSeeds Sf' Sn' Bad'
local notation "sites'" => generatedSeedSites X L flag Sf' Sn' Bad'

/-- The original direct seed query is a cylinder of precisely the
reverse possible selection roster. No requirement to agree on all
unqueried stage seeds. Negative answers are necessary. -/
theorem actualCReverseDirectAgreement (query : Finset Y)
    (h : ∀ s∈actualCReverseSeedLabels X L flag query, s∈Chosen ↔ s∈Chosen') :
    Disjoint query (actualOldWholeSiteActualSeedSites432 sites) ↔
      Disjoint query (actualOldWholeSiteActualSeedSites432 sites') := by
  classical
  have he : (∃s∈actualCReverseSeedLabels X L flag query,s∈Chosen) ↔
      ∃s∈actualCReverseSeedLabels X L flag query,s∈Chosen' := by
    constructor
    · rintro ⟨s,hs,hsel⟩
      exact ⟨s,hs,(h s hs).mp hsel⟩
    · rintro ⟨s,hs,hsel⟩
      exact ⟨s,hs,(h s hs).mpr hsel⟩
  have hh := (actualCReverseSelectedHit X L flag Sf Sn Bad query).trans
    (he.trans (actualCReverseSelectedHit X L flag Sf' Sn' Bad' query).symm)
  exact not_iff_not.mp hh

/-- Exact positive/negative actual frozen predicate is a cylinder of
its original two-endpoint nested query AND actual forest bit. -/
theorem actualCReverseFrozenAgreement (r : ℝ) (e : Link N.val)
    (tree tree' : Link N.val → Bool) (htree : tree e=tree' e)
    (h : ∀ s∈actualCReverseSeedLabels X L flag
      (actualOldWholeSiteFreezeSeedTests432 (N:=N)(M:=M) L r e), s∈Chosen ↔ s∈Chosen') :
    actualFrozenLink sites L r tree e=actualFrozenLink sites' L r tree' e := by
  classical
  let query := actualOldWholeSiteFreezeSeedTests432 (N:=N)(M:=M) L r e
  have hq : (∃s : Chosen,∃y∈sites s,
      dist (nativeCenteredParent (m:=M.val) L e.1) y≤10*r ∨
      dist (nativeCenteredParent (m:=M.val) L (advance e.1 e.2)) y≤10*r) ↔
      ∃s∈actualCReverseSeedLabels X L flag query,s∈Chosen := by
    constructor
    · rintro ⟨s,y,hy,hd⟩
      refine ⟨s.val,(actualCReverseSeedLabels_mem X L flag query s.val).mpr ?_,s.property⟩
      refine ⟨y,?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
      exact (actualCReverseSelectedSites X L flag Sf Sn Bad s) ▸ hy
    · rintro ⟨s,hs,hsel⟩
      let t : Chosen := ⟨s,hsel⟩
      obtain ⟨y,hy,hy'⟩ := (actualCReverseSeedLabels_mem X L flag query s).mp hs
      refine ⟨t,y,?_,(Finset.mem_filter.mp hy').2⟩
      rw [actualCReverseSelectedSites X L flag Sf Sn Bad t]
      exact hy
  have hq' : (∃s : Chosen',∃y∈sites' s,
      dist (nativeCenteredParent (m:=M.val) L e.1) y≤10*r ∨
      dist (nativeCenteredParent (m:=M.val) L (advance e.1 e.2)) y≤10*r) ↔
      ∃s∈actualCReverseSeedLabels X L flag query,s∈Chosen' := by
    constructor
    · rintro ⟨s,y,hy,hd⟩
      refine ⟨s.val,(actualCReverseSeedLabels_mem X L flag query s.val).mpr ?_,s.property⟩
      refine ⟨y,?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
      exact (actualCReverseSelectedSites X L flag Sf' Sn' Bad' s) ▸ hy
    · rintro ⟨s,hs,hsel⟩
      let t : Chosen' := ⟨s,hsel⟩
      obtain ⟨y,hy,hy'⟩ := (actualCReverseSeedLabels_mem X L flag query s).mp hs
      refine ⟨t,y,?_,(Finset.mem_filter.mp hy').2⟩
      rw [actualCReverseSelectedSites X L flag Sf' Sn' Bad' t]
      exact hy
  have he : (∃s∈actualCReverseSeedLabels X L flag query,s∈Chosen) ↔
      ∃s∈actualCReverseSeedLabels X L flag query,s∈Chosen' := by
    constructor
    · rintro ⟨s,hs,hsel⟩
      exact ⟨s,hs,(h s hs).mp hsel⟩
    · rintro ⟨s,hs,hsel⟩
      exact ⟨s,hs,(h s hs).mpr hsel⟩
  unfold actualFrozenLink
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact and_congr (by rw [htree]) (hq.trans (he.trans hq'.symm))

/-- Complete original remote query agreement includes every direct
and nested seed selection and all queried actual forest bits. This
applies directly to the actual C one-copy R and length-eligible branch. -/
theorem actualCReverseCompleteRemoteAgreement {Q : Type} [DecidableEq Q]
    (mult : Q→ℕ) (r : ℝ) (R : ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult)
    (c : Σ q : Q,Fin (mult q)) (tree tree' : Link N.val→Bool)
    (hTree : ∀ e∈actualOldWholeSiteFreezeTestLinks432 L r R c, tree e=tree' e)
    (hSeed : ∀ s∈actualCReverseSeedLabels X L flag
      (actualOldWholeSiteCompleteRemoteQuery432 L r R c), s∈Chosen ↔ s∈Chosen') :
    actualOldWholeSiteCompleteRemote432 L sites r tree R c=
      actualOldWholeSiteCompleteRemote432 L sites' r tree' R c := by
  classical
  have hD : Disjoint (actualOldWholeSiteRemote600Read432 L r R c)
        (actualOldWholeSiteActualSeedSites432 sites) ↔
      Disjoint (actualOldWholeSiteRemote600Read432 L r R c)
        (actualOldWholeSiteActualSeedSites432 sites') := by
    apply actualCReverseDirectAgreement X L flag Sf Sn Bad Sf' Sn' Bad'
    intro s hs
    apply hSeed s
    exact actualCReverseSeedLabels_mono X L flag (fun y hy => Finset.mem_union_left _ hy) hs
  have hF (e : Link N.val) (he : e∈actualOldWholeSiteFreezeTestLinks432 L r R c) :
      actualFrozenLink sites L r tree e=actualFrozenLink sites' L r tree' e := by
    apply actualCReverseFrozenAgreement X L flag Sf Sn Bad Sf' Sn' Bad' r e tree tree' (hTree e he)
    intro s hs
    apply hSeed s
    apply actualCReverseSeedLabels_mono X L flag ?_ hs
    intro y hy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,hy⟩)
  unfold actualOldWholeSiteCompleteRemote432
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  refine and_congr hD ?_
  constructor
  · intro h e he
    rw [← hF e he]
    exact h e he
  · intro h e he
    rw [hF e he]
    exact h e he

end Step17Source.Occupied.ExplicitRawC234Jan02
