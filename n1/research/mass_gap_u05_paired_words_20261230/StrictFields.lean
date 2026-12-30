import PairedWords.GaugeSmear
import PairedWords.AdmitBasis
import PairedWords.LinkWord

/-! All the admissibility conditions hold for the actual finite renormalization, on sufficiently fine grids. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}
open TwistedVacuum
variable {μ : Fin 4} {G : Set Label} {w w' : Word}

theorem before_good (D : Notes tr) (i N : ℕ) (μ : Fin 4) (p : Mark) :
    beforeOrder D i N μ p ∈ Good (tr.size i N) :=
  (Good _).sub_mem (good_smear D.R i N p.1 (shiftT (delta tr μ N) p.2))
    (good_const (algebraMap ℂ (Obs (tr.size i N)) (D.z i N p.1 (shiftT (delta tr μ N) p.2))))

theorem product_good (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w : Word) :
    fieldProduct D i N μ w ∈ Good (tr.size i N) := by
  induction w with
  | nil => exact good_const 1
  | cons p w ih => exact good_mul (before_good D i N μ p) ih

theorem physical_fine (D : Notes tr) (hd : 0 < δ) (hw : Strict tr i μ δ G w) :
    ∀ᶠ N in atTop, Physical (μ-1) (fieldProduct D i N μ w) := by
  obtain ⟨d,h⟩ := word_dimension w
  filter_upwards [fine_mesh tr i d μ hd] with N hn
  have hh (p : Mark) (hp : p ∈ w) :
      stencil tr i N (shiftT (delta tr μ N) p.2) d ⊆ upper (μ-1) :=
    fun _ hy => stencil_right hn.1 hd hw hp hn.2.1 hn.2.2 hy
  refine ⟨product_good D i N μ w,?_,?_,gauge_word D i N μ w⟩
  · exact fun U => local_list (fun p hp => local_raise (hh p hp)
      (beforeOrder_slots D i N μ (h p hp) U))
  · intro U V e
    apply congrArg List.prod
    exact List.map_congr_left fun p hp => beforeOrder_links D i N μ (h p hp) (e.restrict (hh p hp))

#print axioms PairedWords.before_good
#print axioms PairedWords.product_good
#print axioms PairedWords.physical_fine

end PairedWords
end
