import PairedWords.AveragedCoefficients

/-! The reflection rule on the constant coefficients gives the exact link identity, even for test functions that are not supported away from the seam. -/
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
open scoped ComplexOrder
variable {k : ℕ} {W : Fin k → Word} {β u : ℝ}
open LatticeDag.Symmetry

theorem number_star (tr : Trajectory) (i N : ℕ) (μ : Fin 4) (f : Test)
    {z z' : List (Fin 4) →₀ ℂ}
    (h : ∀ γ, z' γ = LatticeDag.Symmetry.sign (μ-1) γ * star (z γ)) :
    averagedNumber tr i N z' (shiftT (delta tr μ N) (reflT μ f)) =
      conj (averagedNumber tr i N z (shiftT (delta tr μ N) f)) := by
  have e : z'.support ⊆ z.support := by
    intro γ hγ
    rw [Finsupp.mem_support_iff] at hγ ⊢
    exact fun he => hγ (by rw [h,he,star_zero,mul_zero])
  unfold averagedNumber
  rw [← Equiv.sum_comp (planePerm (n := tr.size i N) (μ-1)),map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul,map_pow,Complex.conj_ofReal,Finsupp.sum_of_support_subset _ e _ (by simp),
    Finsupp.sum,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  change profile γ _ (tr.pos i N (reflect (μ-1) x)) * z' γ = _
  rw [derivative_mirror,h,mul_mul_mul_comm,LatticeDag.Symmetry.sign_sq,one_mul,map_mul]
  rfl

theorem number_gridded {z : Constants}
    (ht : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (hz : ∀ i N V f, D.z i N V f = averagedNumber (massless tr) i N (z i N V) f)
    (hm : ∀ μ i N V γ, z i N (lrefl μ V) γ = LatticeDag.Symmetry.sign μ γ * star (z i N V γ)) :
    Gridded D i μ := by
  intro V _
  apply Eventually.of_forall
  intro N f
  rw [hz,hz,ht]
  exact number_star (massless tr) i N μ f (hm _ _ _ _)

#print axioms PairedWords.number_star
#print axioms PairedWords.number_gridded

end PairedWords
end
