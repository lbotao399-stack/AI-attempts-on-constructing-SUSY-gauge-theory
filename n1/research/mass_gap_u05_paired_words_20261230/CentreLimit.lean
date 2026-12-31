import PairedWords.Comparison
import PairedWords.Return
import PairedWords.Cost

/-! The link-plane comparison alone controls all nearby pairs and gives the coordinate-plane limit. -/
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

def AtPeriod (D : Notes tr) (i : ℕ) (μ : Fin 4) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → Comparison D i μ W

theorem AtPeriod.pair_bound (c : AtPeriod D i μ) : PairBound D i μ (delta tr μ) := by
  intro δ hd p q hp hq
  have e (j : Fin 2) : Strict tr i μ δ D.G (![p,q] j) := by
    fin_cases j
    · exact hp
    · exact hq
  obtain ⟨C,hC⟩ := (c δ hd 2 ![p,q] e).bound
  exact ⟨C,hC.mono fun N hN => hN 0 1⟩

def actualMatrix (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun x y => wordO D.R D.z i N (doubled D μ (W x) (W y))

variable {W : Fin k → Word}

theorem AtPeriod.distance (c : AtPeriod D i μ) (h : Conventions D)
    (hz : ScalarContinuous D i D.G) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∃ P : Plane tr i N μ k, Gram P.matrix ∧
      ∀ x y, ‖actualMatrix D i N μ W x y - P.matrix x y‖ ≤ ε := by
  have hm : ∀ᶠ N in atTop, ∀ x y, ‖actualMatrix D i N μ W x y -
      shiftMatrix D i N μ W x y‖ < ε/2 := by
    simp only [eventually_all]
    intro x y
    have ht := (return_pair h hz c.pair_bound hd (hw x) (hw y) (delta_limit tr μ)).norm
    rw [norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (half_pos he))
  filter_upwards [hm,(c δ hd k W hw).close (half_pos he)] with N hN ht
  obtain ⟨P,hp,he'⟩ := ht
  refine ⟨P,hp,fun x y => ?_⟩
  simpa only [add_halves] using
    (norm_sub_le_norm_sub_add_norm_sub (actualMatrix D i N μ W x y)
      (shiftMatrix D i N μ W x y) (P.matrix x y)).trans (add_le_add (hN x y).le (he' x y))

#print axioms PairedWords.AtPeriod
#print axioms PairedWords.AtPeriod.pair_bound
#print axioms PairedWords.actualMatrix
#print axioms PairedWords.AtPeriod.distance

end PairedWords
end
