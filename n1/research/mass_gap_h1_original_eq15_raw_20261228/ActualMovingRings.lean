import XuGap.ActualMovingOddPatch
import XuGap.MeasureSum
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (p : EnergyCut (G.P 0) T.cut)

theorem actualMoving_rings (K : ℂ→ℝ) (hK : ∀ z,0≤K z) (L : ℝ) (hL : 0<L) :
    ∃ C : ℝ, 0≤C ∧ ∀ {E r τ : ℝ} (he : 0<E) (hr : 0<r), r*E=L → 0<τ →
      ∀ (Y : H→L[ℂ] H) (_b : TransferBand (r*E) (T.moving Y E r)),
      (∀ z, CutRep T E (G.spinP z) (cutSpinSymbol E z)) →
      (∀ z (a : Fin 3→ℝ), (∀ i,0<a i) → ∀ x:Momentum,
        ‖∫ y, boxKernel spatialKernel a 0 y • bandAct (G.scaledRealCut z p he hr) false (T.moving Y E r (x+spaceVector y))‖≤
          K z*√(a 0*a 1*a 2)) →
        ‖shellRead centerRing.test τ (T.moving Y E r)‖≤C*√τ := by
  obtain ⟨n,f,q,hf,heq⟩ := angular_cover 1 1 centerRing centerRing_zero
  let z (i : Fin n) := (q i).z 0
  have hi (i : Fin n) (k : Momentum) (h : k ∈ tsupport (f i).f) :
      ⟪k,(2:ℝ) • nullChart (z i)⟫_ℝ ≠ 0 := by
    rw [real_inner_smul_right]
    exact mul_ne_zero two_ne_zero (Set.mem_iInter.mp (hf i h).2 0)
  choose d hd hs using fun i=>patch_divide (f i) _ (hi i)
  let c (i : Fin n) := 2*spinCost (z i)*oddPatchCost (d i) (K (z i)) 8*√L
  have hc (i : Fin n) : 0≤c i := by
    have h1 := spinCost_nonneg (z i)
    have h2 := shellCost_nonneg (d i)
    have h3 := hK (z i)
    unfold c oddPatchCost
    positivity
  refine ⟨∑ i,c i,Finset.sum_nonneg (fun i _=>hc i),?_⟩
  intro E r τ he hr hEL ht Y b hRep hOdd
  rw [shellRead_pieces (T.moving_regular Y he.le r) τ centerRing f heq,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=> ?_))
  have h := actualMovingPatch_ofOddBox T G p he hr hRep Y b (hK (z i)) (z i)
    (hOdd (z i)) ht (fun k h' => radius_of_subtest (g:=f i) (χ:=centerRing)
      (fun _ t=>(hf i t).1) (fun _=>centerRing_bound) _ (hs i k h')) (hd i)
  rw [hEL] at h
  exact h

#print axioms XuGap.actualMoving_rings
end XuGap