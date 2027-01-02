import PricePackets
import YM.CF.Scree.Brief

/-! # Locality and frozen directions of the compulsory price packets -/

set_option maxHeartbeats 850000
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup YM.WilsonStartup.Start
open YM.CF YM.CF.Cube YM.CF.Skye
open scoped Classical

variable {G : Gauge} {n : Side} {D : RG.Clip} {a : BudgetPoint}

/-- One padded region contains all the links read by the flag test. -/
theorem price_inspected_subset (ha : 2 ≤ a.B) (X : Support n) :
    RG.inspected X ⊆ region a X := by
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · exact subset_region a X hy
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hy
  by_cases h : Disjoint X (touched p)
  · simp [h] at hp
  rw [if_neg h] at hp
  exact priceAttach_touched (p := p) (D := X) ha (fun hd => h hd.symm) hp

/-- Two applications of the padding rule cost at most four times B. -/
theorem price_inspected_region (ha : 2 ≤ a.B) (X : Support n) :
    RG.inspected (region a X) ⊆ Lattice.halo (4 * a.B) X := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := Finset.mem_biUnion.mp (price_inspected_subset ha (region a X) hy)
  obtain ⟨x, hx, hxz⟩ := Finset.mem_biUnion.mp hz
  refine halo_spec.mpr ⟨x, hx, ?_⟩
  have h1 := (mem_pad a z x).mp hxz
  have h2 := (mem_pad a y z).mp hzy
  have h3 := separation_triangle x z y
  omega

theorem price_openG_agrees (ha : 2 ≤ a.B) (X : Support (More n)) (V : Pane n)
    (z : Scree.tangD n) :
    Agrees (RG.inspected (region a X)) (RG.increment V (Scree.openG a X z)) V := by
  intro e he _
  obtain ⟨x, hx, hd⟩ := halo_spec.mp (price_inspected_region ha X he)
  have he' : e.1 ∈ Lattice.halo (5 * a.B) X := halo_spec.mpr ⟨x, hx, by omega⟩
  have hmeet : ¬ Disjoint (Skye.ends e) (Lattice.halo (5 * a.B) X) :=
    Finset.not_disjoint_iff.mpr ⟨e.1, Finset.mem_insert_self .., he'⟩
  simp [RG.increment, Scree.openG, hmeet]

/-- On dormant addresses the raw factor vanishes everywhere. On an active
address its original support is exactly the region of its inventory. -/
theorem pricePackets_reads (f r : ℝ → ℝ) (hD : Decent D a) (b : ℝ) (i : ℕ) :
    UsesFinal a.threshold (region a (inventory n i)) ((pricePackets G n f r D a b).K i) := by
  intro U V huv hflags
  have hraw : UsesFinal a.threshold (extent n i) ((raw G n D a b).K i) :=
    (forcedFamily (G := G) (n := n) hD b).reads i
  have heq : (raw G n D a b).K i U = (raw G n D a b).K i V := by
    by_cases hi : actual n a i
    · have he : extent n i = region a (inventory n i) := hi.2.2
      rw [he] at hraw
      exact hraw U V huv hflags
    · have hz (W : Config G n) : (raw G n D a b).K i W = 0 :=
        Classical.byContradiction fun h => hi (admitted_actual h)
      exact (hz U).trans (hz V).symm
  exact congrArg₂ (· * ·) heq (priceAttach_local r hD.radius (inventory n i) U V huv)

theorem pricePackets_local (f r : ℝ → ℝ) (hD : Decent D a) (b : ℝ) (i : ℕ) :
    LocalOn (RG.inspected (region a (inventory n i))) ((pricePackets G n f r D a b).K i) :=
  UsesFinal.allReads _ _ _ (pricePackets_reads (G := G) (n := n) f r hD b i)

/-- When both values are live, admission already identifies both sets of flags. -/
theorem pricePackets_local_live (f r : ℝ → ℝ) (hD : Decent D a) (b : ℝ) (i : ℕ)
    (U V : Config G n) (h : Agrees (region a (inventory n i)) U V)
    (hU : (pricePackets G n f r D a b).K i U ≠ 0)
    (hV : (pricePackets G n f r D a b).K i V ≠ 0) :
    (pricePackets G n f r D a b).K i U = (pricePackets G n f r D a b).K i V := by
  have had (W : Config G n) (hw : (pricePackets G n f r D a b).K i W ≠ 0) :
      region a (inventory n i) ∩ flags a.threshold W = inventory n i := by
    have hv : (raw G n D a b).K i W ≠ 0 := left_ne_zero_of_mul hw
    have he : extent n i = region a (inventory n i) := (admitted_actual hv).2.2
    rw [← he]
    exact ((forcedFamily (G := G) (n := n) hD b).permit i W hv).1
  exact pricePackets_reads f r hD b i U V h ((had U hU).trans (had V hV).symm)

theorem pricePackets_frozen (f r : ℝ → ℝ) (hD : Decent D a) (b : ℝ) (i : ℕ)
    (V : Pane n) (z : Scree.tangD n) :
    (pricePackets SU.group (More n) f r D a b).K i
        (RG.increment V (Scree.openG a (inventory (More n) i) z)) =
      (pricePackets SU.group (More n) f r D a b).K i V :=
  pricePackets_local (G := SU.group) (n := More n) f r hD b i _ V
    (price_openG_agrees hD.radius (inventory (More n) i) V z)

end Paper.Occupied
