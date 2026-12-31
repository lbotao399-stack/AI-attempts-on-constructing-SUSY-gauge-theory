import PairedWords.GaugePolynomial
import PairedWords.GaugeRead
import PairedWords.ContactPacket

/-! Gauge covariance of the exact smeared polynomials with the prescribed scalar still in place. -/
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

theorem gauge_smear (R : Renormalization tr) (i N : ℕ) (V : Label) (f : Test)
    (g : Site (tr.size i N) → SU2) (U : Config (tr.size i N)) :
    R.smear i N V f (gauge ∅ g U) = changeSlots g (R.smear i N V f U) := by
  obtain ⟨d,hd⟩ := label_exists_dim V
  simp only [Renormalization.smear,Finsupp.sum,map_sum,map_smul]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ • ·) (Finset.sum_congr rfl fun γ _ => ?_)
  rw [poly_gauge g U _ _ (R.ren_dim i N d V hd γ)]

theorem gauge_before (D : Notes tr) (i N : ℕ) (μ : Fin 4) (p : Mark)
    (g : Site (tr.size i N) → SU2) (U : Config (tr.size i N)) :
    beforeOrder D i N μ p (gauge ∅ g U) = changeSlots g (beforeOrder D i N μ p U) := by
  have e (tr : Trajectory) (R : Renormalization tr) (V : Label) (f : Test) (z : ℂ)
      (t : Site (tr.size i N) → SU2) (W : Config (tr.size i N)) :
      R.smear i N V f (gauge ∅ t W) - algebraMap ℂ (Obs (tr.size i N)) z =
      changeSlots t (R.smear i N V f W - algebraMap ℂ (Obs (tr.size i N)) z) := by
    rw [gauge_smear,map_sub,AlgHom.commutes]
  exact e (massless tr) D.R p.1 _ _ g U

theorem gauge_word (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w : Word)
    (g : Site (tr.size i N) → SU2) (U : Config (tr.size i N)) :
    fieldProduct D i N μ w (gauge ∅ g U) = changeSlots g (fieldProduct D i N μ w U) := by
  simp only [fieldProduct,gauge_before,map_list_prod,List.map_map,Function.comp_def]

#print axioms PairedWords.gauge_smear
#print axioms PairedWords.gauge_before
#print axioms PairedWords.gauge_word

end PairedWords
end
