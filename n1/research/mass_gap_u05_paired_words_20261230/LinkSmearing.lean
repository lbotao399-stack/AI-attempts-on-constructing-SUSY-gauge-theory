import PairedWords.LinkJet
import PairedWords.Unordered
import PairedWords.Averaging

/-! The translated smearing and its scalar transform in field order with the link reflection. -/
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
open LatticeDag.Symmetry
variable {V : Label}

theorem smear_link (h : EvenBox (tr.size i N)) (hd : 0 < δ) (hw : Strict tr i μ δ G w)
    (hp : p ∈ w) (hc : covariantAt D i N μ p.1) (U : Config (tr.size i N)) :
    D.R.smear i N (D.θ μ p.1) (shiftT (delta tr μ N) (reflT μ p.2)) U =
    linkStar (μ-1) (D.R.smear i N p.1 (shiftT (delta tr μ N) p.2) (mirror (μ-1) U)) := by
  let P := D.R.ren i N p.1
  let Q := D.R.ren i N (D.θ μ p.1)
  have he : Q.support ⊆ P.support := by
    intro γ hγ
    rw [Finsupp.mem_support_iff] at hγ ⊢
    intro e
    apply hγ
    change D.R.ren i N (D.θ μ p.1) γ = 0
    rw [hc γ,show D.R.ren i N p.1 γ = 0 from e,map_zero,smul_zero]
  unfold Renormalization.smear
  rw [map_sum,← Equiv.sum_comp (planePerm (n := (massless tr).size i N) (μ-1))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smulₛₗ,map_pow,Complex.conj_ofReal]
  congr 1
  rw [Finsupp.sum_of_support_subset _ he _ (by simp),Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hc γ]
  exact jet_term h hd hw hp γ x U _

theorem mark_link (h : EvenBox (tr.size i N)) (hd : 0 < δ) (hw : Strict tr i μ δ G w)
    (hp : p ∈ w) (hc : covariantAt D i N μ p.1) (hz : GridStar D i N μ p.1)
    (U : Config (tr.size i N)) :
    beforeOrder D i N μ (reflM D.θ μ p) U =
      linkStar (μ-1) (beforeOrder D i N μ p (mirror (μ-1) U)) := by
  have e (n : ℕ) [NeZero n] (a : Fin 4) (X : Obs n) (z : ℂ) :
      linkStar a (X - algebraMap ℂ (Obs n) z) =
        linkStar a X - algebraMap ℂ (Obs n) (star z) := by rw [map_sub,link_scalar]
  simp only [beforeOrder,reflM,hz p.2]
  exact (congrArg₂ (· - ·) (smear_link h hd hw hp hc U) rfl).trans (e _ _ _ _).symm

#print axioms PairedWords.smear_link
#print axioms PairedWords.mark_link

end PairedWords
end
