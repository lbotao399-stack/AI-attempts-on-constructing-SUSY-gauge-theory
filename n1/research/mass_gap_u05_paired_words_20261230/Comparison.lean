import PairedWords.Normalized

/-! Compare all entries with one physical scale. Constants may depend on the retained level. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open TwistedVacuum

def Comparison (D : Notes tr) (i : ℕ) (μ : Fin 4) (w : Fin k → Word) : Prop :=
  ∃ tail : ℕ → ℝ, Tendsto tail atTop (𝓝 0) ∧
    ∀ᶠ t in atTop, ∃ C : ℝ, ∀ᶠ N in atTop, ∃ P : Plane tr i N μ k,
      (∀ x, ‖P.raw x x‖ ≤ C * ‖denominatorA tr i N‖) ∧
      ∀ x y, ‖rawMatrix D i N μ w x y - P.raw x y‖ ≤
        (tail t + C * allowance t N) * ‖denominatorA tr i N‖

variable {W : Fin k → Word}

theorem Comparison.bound (c : Comparison D i μ W) :
    ∃ B : ℝ, ∀ᶠ N in atTop, ∀ x y, ‖shiftMatrix D i N μ W x y‖ ≤ B := by
  obtain ⟨tail,_,ht⟩ := c
  obtain ⟨t,C,hC⟩ := ht.exists
  have hm : Tendsto (fun N => C * allowance t N) atTop (𝓝 0) := by
    simpa using (allowance_limit t).const_mul C
  refine ⟨tail t + 1 + (C + C),?_⟩
  filter_upwards [hC,boxes tr i,hm.eventually (gt_mem_nhds zero_lt_one)] with N hN hn hu x y
  obtain ⟨P,h1,h2⟩ := hN
  have hd (j : Fin k) : (P.matrix j j).re ≤ C :=
    (Complex.re_le_norm _).trans (P.diagonal (h1 j))
  have hs := norm_add_le (shiftMatrix D i N μ W x y - P.matrix x y) (P.matrix x y)
  rw [sub_add_cancel] at hs
  change C * allowance t N < 1 at hu
  exact hs.trans
    (add_le_add ((compare_raw P (h2 x y)).trans (add_le_add le_rfl hu.le))
      (((P.gram hn).from_diagonal x y).trans (add_le_add (hd x) (hd y))))

theorem Comparison.close (c : Comparison D i μ W) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∃ P : Plane tr i N μ k, Gram P.matrix ∧
      ∀ x y, ‖shiftMatrix D i N μ W x y - P.matrix x y‖ ≤ ε := by
  obtain ⟨tail,ht,h⟩ := c
  obtain ⟨t,⟨C,hC⟩,hu⟩ := (h.and (ht.eventually (gt_mem_nhds (half_pos he)))).exists
  have hm : Tendsto (fun N => C * allowance t N) atTop (𝓝 0) := by
    simpa using (allowance_limit t).const_mul C
  filter_upwards [hC,boxes tr i,hm.eventually (gt_mem_nhds (half_pos he))] with N hN hn hN'
  obtain ⟨P,_,hP⟩ := hN
  refine ⟨P,P.gram hn,fun x y => (compare_raw P (hP x y)).trans ?_⟩
  change tail t < ε/2 at hu
  change C * allowance t N < ε/2 at hN'
  linarith

#print axioms PairedWords.Comparison
#print axioms PairedWords.Comparison.bound
#print axioms PairedWords.Comparison.close

end PairedWords
end
