import MagneticVacuum.Selection
import MagneticVacuum.Menu
import PeriodicTests.Selection

/-! Under the separately named bounds, a signal is equivalent to one separated pair on finite rectangles. -/

noncomputable section

open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi
namespace MagneticVacuum
variable {P : Programme}

open LatticeDag.BoundsSplit FixedWords

def Witness (X : Auxiliary P) : Prop :=
  ∃ f g : Test, SepP X.d [f,g] ∧ ∃ b : ℝ, 0 < b ∧
    Rectangles fun i N =>
      b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ ‖numerator X i N (f,g)‖

theorem signal_of_witness {X : Auxiliary P} (h : Witness X) : Signal X := by
  obtain ⟨f, g, sep, b, hb, h⟩ := h
  obtain ⟨p, c, hp, hc, high⟩ := (rectangles_iff _).1 h
  exact ⟨p, c, hp, hc, detect_single sep hb
    (high.mono fun _ hi => hi.mono fun _ hn => (numerator_norm X _ _ (f,g) b).mp hn)⟩

theorem witness_of_signal {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr}
    (hA : Basis P.R z D) {X : Auxiliary P} (hP : PeriodicTests.Pointwise X)
    {V : Label} (hv : PlusExact X V) (h : Signal X) : Witness X := by
  obtain ⟨s, hs⟩ := selection hA h
  obtain ⟨q,e,hq,he,cv⟩ := PeriodicTests.converges_tests hA hP s
  have d := hs q e hq he
  push_neg at d
  obtain ⟨f,g,sep,nt⟩ := d
  obtain ⟨u, hu⟩ := cv.words [(V,f),(V,g)] sep
  simp only [← pair_of_exact hv] at hu
  have hn : u ≠ 0 := by
    rintro rfl
    exact nt (by simpa only [sub_zero] using tiny_of_iterLim hu)
  have hp := norm_pos_iff.mpr hn
  refine ⟨f, g, sep, ‖u‖/2, half_pos hp, (rectangles_iff _).2
    ⟨s.p ∘ q, s.c ∘ e, s.hp.comp hq, s.hc.comp he, ?_⟩⟩
  obtain ⟨v, inner, outer⟩ := hu
  filter_upwards [inner, outer.norm.eventually (lt_mem_nhds (half_lt_self hp))] with i hi hvi
  filter_upwards [hi.norm.eventually (lt_mem_nhds hvi)] with N hN
  exact (numerator_norm X _ _ (f,g) _).mpr (le_of_lt hN)

end MagneticVacuum

#print axioms MagneticVacuum.signal_of_witness
#print axioms MagneticVacuum.witness_of_signal
