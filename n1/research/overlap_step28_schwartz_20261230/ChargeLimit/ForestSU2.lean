import ChargeLimit.ForestMass
import ChargeLimit.ForestWilson

/-! An anchored gauge representative for each actual constrained field, with a global bound. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

open scoped Matrix.Norms.L2Operator Topology
open Force (chord)
variable {U V : GaugeField (N*2)} {t : Paper.Lattice (N*2) → SU2}

theorem su_section (U : GaugeField (N*2)) :
    ∃! t : Paper.Lattice (N*2) → SU2, Anchored t ∧ Fixed (gaugeTransform t U) :=
  section_exists U

theorem product (U : GaugeField (N*2)) : fermionLinks (reduce U) = fermionLinks U :=
  preserve U

theorem control (h : Fixed U) :
    linkSq chord U ≤ 64 * Tree.wilson U + 16 * linkSq chord (fermionLinks U) := by
  rw [← actual]
  exact su.all h

theorem exact_fiber (h : Fixed U) (hc : fermionLinks U = 1) :
    linkSq chord U ≤ 32 * Tree.wilson U := by
  rw [← actual]
  exact su.fiber h hc

theorem bounded (U : GaugeField (N*2)) :
    linkSq chord (reduce U) ≤ 64 * Tree.wilson U + 16 * linkSq chord (fermionLinks U) := by
  simpa only [reduce_wilson,product] using control (fixed U)

lemma link_le (U : GaugeField N) (e : Lattice N × Fin 4) :
    chord (U e) ^ 2 ≤ linkSq chord U := by
  exact (Finset.single_le_sum (f:=fun x => chord (U (x,e.2))^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ e.1)).trans (Finset.single_le_sum
      (f:=fun i => ∑ x, chord (U (x,i))^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ e.2))

lemma no_links (U : GaugeField N) (h : linkSq chord U ≤ 0) : U = 1 := by
  funext e
  have he := (link_le U e).trans h
  have hz : chord (U e) = 0 := by nlinarith
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hz))

theorem isolated (h : Fixed U) (hc : fermionLinks U = 1) (he : Tree.wilson U = 0) :
    U = 1 := no_links U (by linarith [exact_fiber h hc])

theorem flat_orbit (hc : fermionLinks U = 1) (he : Tree.wilson U = 0) :
    ∃ t : Paper.Lattice (N*2) → SU2, Anchored t ∧ gaugeTransform t U = 1 :=
  ⟨lift U,anchor U,isolated (fixed U) ((product U).trans hc) ((reduce_wilson U).trans he)⟩

end ChargeLimit.Forest
