import PairedWords.StencilHalf
import PairedWords.Deletion

/-! Remove exactly the contact ordering. Keep the prescribed scalar, derivatives, translations and the full renormalization. -/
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

theorem word_dimension (w : Word) : ∃ d : ℕ, ∀ p ∈ w, p.1 ∈ Label.dim d := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons p w ih =>
    obtain ⟨a,ha⟩ := label_exists_dim p.1
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a b,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact labelDim_mono (le_max_left _ _) ha
    · exact labelDim_mono (le_max_right _ _) (hb q hq)

def beforeOrder (D : Notes tr) (i N : ℕ) (μ : Fin 4) (p : Mark) (U : Config (tr.size i N)) :
    Obs (tr.size i N) :=
  let f := shiftT (delta tr μ N) p.2
  D.R.smear i N p.1 f U - algebraMap ℂ (Obs ((massless tr).size i N)) (D.z i N p.1 f)

theorem order_constant (n : ℕ) [NeZero n] (z : ℂ) :
    order (algebraMap ℂ (Obs n) z) = algebraMap ℂ (Obs n) z := by
  have e : order (1 : Obs n) = 1 := by rw [← mon_nil,order_mon,orderWord,mon_nil]
  rw [Algebra.algebraMap_eq_smul_one,map_smul,e]

theorem mark_again (D : Notes tr) (i N : ℕ) (μ : Fin 4) (p : Mark)
    (U : Config (tr.size i N)) : order (beforeOrder D i N μ p U) = liftField D i N μ p U := by
  have e (n : ℕ) [NeZero n] (X : Obs n) (z : ℂ) :
      order (X - algebraMap ℂ (Obs n) z) = order X - algebraMap ℂ (Obs n) z := by
    rw [map_sub,order_constant]
  exact e ((massless tr).size i N) (D.R.smear i N p.1 (shiftT (delta tr μ N) p.2) U)
    (D.z i N p.1 (shiftT (delta tr μ N) p.2))

theorem beforeOrder_slots (D : Notes tr) (i N : ℕ) (μ : Fin 4) (h : p.1 ∈ Label.dim d)
    (U : Config (tr.size i N)) :
    beforeOrder D i N μ p U ∈ localized (stencil tr i N (shiftT (delta tr μ N) p.2) d) :=
  Submodule.sub_mem _ (smeared_slots D.R i N h _ U) (local_scalar _ _)

theorem beforeOrder_links (D : Notes tr) (i N : ℕ) (μ : Fin 4) (h : p.1 ∈ Label.dim d)
    {U V : Config (tr.size i N)}
    (hl : OnLinks (stencil tr i N (shiftT (delta tr μ N) p.2) d) U V) :
    beforeOrder D i N μ p U = beforeOrder D i N μ p V := by
  dsimp only [beforeOrder]
  rw [smeared_links D.R i N h _ U V hl]

#print axioms PairedWords.word_dimension
#print axioms PairedWords.beforeOrder
#print axioms PairedWords.order_constant
#print axioms PairedWords.mark_again
#print axioms PairedWords.beforeOrder_slots
#print axioms PairedWords.beforeOrder_links

end PairedWords
end
