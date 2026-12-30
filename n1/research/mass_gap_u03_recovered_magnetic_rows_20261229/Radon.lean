import Recovered.Locally

/-! Finite mass on each compact separated set, countable finiteness and exchange. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)


theorem covers (x : PairBox) (e : x ∈ distinctSites) : ∃ k, mask k x = 1 := by
  have h := (chord_distinct _).mpr e
  obtain ⟨k,b⟩ := exists_nat_gt (2/chord x)
  exact ⟨k,mask_one ((div_lt_iff₀ h).mp b).le⟩

theorem ShellSelection.on_compact (a : Z.stays) (K : Set PairBox) (c : IsCompact K)
    (s : K ⊆ distinctSites) : Z.exterior K < ⊤ := by
  rcases Set.eq_empty_or_nonempty K with b|b
  · simp [b]
  obtain ⟨x,h,i⟩ := c.exists_isMinOn b chord.continuous.continuousOn
  have r := (chord_distinct x).mpr (s h)
  obtain ⟨k,u⟩ := exists_nat_gt (2/chord x)
  refine lt_of_le_of_lt (measure_mono ?_) ((Z.can_read a (mask_supported k)).measure_ge_lt_top
    zero_lt_one)
  intro y v
  exact (mask_one (((div_lt_iff₀ r).mp u).le.trans
    (mul_le_mul_of_nonneg_left (i v) (Nat.cast_nonneg k)))).ge

theorem ShellSelection.sigma (a : Z.stays) : SigmaFinite Z.exterior := by
  let G (k : ℕ) : Set PairBox := distinctSitesᶜ ∪ {x | 1 ≤ mask k x}
  have h (k : ℕ) : Z.exterior (G k) < ⊤ := by
    have v : Z.exterior (distinctSitesᶜ) = 0 := Z.no_contact a
    refine (measure_union_le _ _).trans_lt ?_
    rw [v,zero_add]
    exact (Z.can_read a (mask_supported k)).measure_ge_lt_top zero_lt_one
  have u : ⋃ k, G k = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases b : x ∈ distinctSites
    · obtain ⟨k,t⟩ := covers x b
      exact Set.mem_iUnion.mpr ⟨k,Or.inr t.ge⟩
    exact Set.mem_iUnion.mpr ⟨0,Or.inl b⟩
  exact ⟨⟨⟨G,fun _ => trivial,h,u⟩⟩⟩

theorem flipped (s : away h) : away (flipPair h) := by
  obtain ⟨k,u⟩ := away_iff.mp s
  refine away_iff.mpr ⟨k,?_⟩
  ext x
  change mask k x * h x.swap = h x.swap
  have e : mask k x.swap * h x.swap = h x.swap := DFunLike.congr_fun u x.swap
  simpa only [mask,ContinuousMap.coe_mk,chord_symm] using e

theorem ShellSelection.symmetric (a : Z.stays) (s : away h) :
    (∫ x, h x.swap ∂Z.exterior) = ∫ x, h x ∂Z.exterior := by
  change (∫ x, flipPair h x ∂Z.exterior) = _
  exact tendsto_nhds_unique_of_eventuallyEq (Z.test_limit a (flipped s)) (Z.test_limit a s)
    (Eventually.of_forall fun _ => amount_symm _ _)

#print axioms XuGap.MagneticGrid.Recovered.covers
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.on_compact
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.sigma
#print axioms XuGap.MagneticGrid.Recovered.flipped
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.symmetric

end XuGap.MagneticGrid.Recovered
end
