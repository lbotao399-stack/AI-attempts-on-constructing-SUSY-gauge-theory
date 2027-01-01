import FixedWords.Ordinary
import FixedWords.Limits

/-! The actual joint extraction in the order required by LatticeGap.Selection. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem windows_A (h : Basis R z D) {k : ℕ}
    (V : Fin k → Label) {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j))
    (hd : ∀ i j, i < j → Disjoint (K i) (K j)) : Windows (famA R) V K :=
  windows_of_price hK (price_A h V hK hd)

/-- The cutoff sequence and the period sequence work for all ordered words at once. -/
theorem selection (h : Basis R z D) : Nonempty (Selection R) := by
  obtain ⟨q, e, hq, he, conv⟩ := window_limits_open (W := {p : E4 × E4 | p.1 ≠ p.2}) (multiA R) isOpen_univ (isOpen_ne_fun continuous_fst continuous_snd) fun _ V _ K _ w =>
    windows_A h V K (fun i j l => Set.disjoint_left.mpr fun x hx hy => w i j l (Set.mk_mem_prod hx hy) rfl)
  let box : ℕ → Schwinger := fun i k V f => limUnder atTop fun N => R.corr (q i) (e N) V f
  let S : Schwinger := fun k V f => limUnder atTop fun i => box i k V f
  refine ⟨q, e, hq, he, S, box, fun k V f hf => ?_⟩
  obtain ⟨v, u, hu, hv⟩ := conv k V f hf.1 (fun _ => Set.subset_univ _) fun i j l p hp same => by
    have a := hf.2 i j l p.1 hp.1 p.2 hp.2
    exact (ne_of_lt a) (congrArg (fun x : E4 => x 0) same)
  have eq : u =ᶠ[atTop] fun i => box i k V f :=
    hu.mono fun i hi => hi.limUnder_eq.symm
  exact ⟨(hu.and eq).mono fun i ⟨hi, ei⟩ => by rw [ei] at hi; exact hi, tendsto_nhds_limUnder ⟨v, hv.congr' eq⟩⟩

end FixedWords

#print axioms FixedWords.windows_A
#print axioms FixedWords.selection
