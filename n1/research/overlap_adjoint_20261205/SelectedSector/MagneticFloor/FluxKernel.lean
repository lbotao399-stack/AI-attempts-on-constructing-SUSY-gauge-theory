import SelectedSector.FluxKinetic

/-! A common zero of the four centred differences is fixed by both
period shifts since the period is even. Neither individual difference
has to be invertible. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic
variable {n : ℕ} [NeZero n]

open scoped ComplexOrder

theorem flux_diff_zero (v : Slot n → ℂ) (hv : fluxKinetic n *ᵥ v = 0) (μ : Fin 4) :
    (fluxFrame n).diff μ *ᵥ v = 0 := by
  let d := (fluxFrame n).diff
  have h : (∑ i : Fin 4, star (d i) * d i) *ᵥ v = 0 := by
    rw [← fluxKinetic_gram, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have e (i : Fin 4) :
      star v ⬝ᵥ ((star (d i) * d i) *ᵥ v) = star (d i *ᵥ v) ⬝ᵥ (d i *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose,
      Matrix.vecMul_conjTranspose, star_star]
  have hs : ∑ i : Fin 4, star (d i *ᵥ v) ⬝ᵥ (d i *ᵥ v) = 0 := by
    have h' := congrArg (dotProduct (star v)) h
    simpa only [Fin.sum_univ_four,Matrix.add_mulVec,dotProduct_add,e,dotProduct_zero] using h'
  exact dotProduct_star_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => dotProduct_star_self_nonneg (d i *ᵥ v))).mp
      hs μ (Finset.mem_univ _))

theorem flux_fixed (v : Slot n → ℂ) (hv : fluxKinetic n *ᵥ v = 0) (μ : Fin 4) (hn : Even n) :
    (Magnetic.shift (identityConfig n) μ ^ n) *ᵥ v = v := by
  let T := (fluxFrame n).T μ
  have hd : ((1/2 : ℂ) • (T - star T)) *ᵥ v = 0 := flux_diff_zero v hv μ
  rw [Matrix.smul_mulVec_assoc,smul_eq_zero,Matrix.sub_mulVec,sub_eq_zero] at hd
  have he := hd.resolve_left (by norm_num)
  have h2 : (T ^ 2) *ᵥ v = v := by
    rw [pow_two,← Matrix.mulVec_mulVec,he,Matrix.mulVec_mulVec,
      show T * star T = 1 from (fluxFrame n).shiftR μ,Matrix.one_mulVec]
  have hpow (k : ℕ) : ((T ^ 2) ^ k) *ᵥ v = v := by
    induction k with
    | zero => rw [pow_zero,Matrix.one_mulVec]
    | succ k ih => rw [pow_succ,← Matrix.mulVec_mulVec,h2,ih]
  obtain ⟨k,hk⟩ := hn
  have hp := hpow k
  rw [← pow_mul,show 2*k = n by omega] at hp
  exact hp

theorem fluxKinetic_unit (g : Geometry) : IsUnit (fluxKinetic g.n) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let w := u - v
  have hw : fluxKinetic g.n *ᵥ w = 0 := by simp [w,Matrix.mulVec_sub,huv]
  have h := congrArg (fun B : Op g.n => B *ᵥ w)
    (flux_cycles (n := g.n) (by have := g.lower; omega))
  change ((_ * _) *ᵥ w) = (0 : Op g.n) *ᵥ w at h
  rw [← Matrix.mulVec_mulVec] at h
  simp only [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,flux_fixed w hw 1 g.even,
    flux_fixed w hw 0 g.even,Matrix.zero_mulVec] at h
  apply sub_eq_zero.mp
  change w = 0
  have h4 : (4 : ℂ) • w = 0 := by rw [← h]; module
  exact (smul_eq_zero.mp h4).resolve_left (by norm_num)

#print axioms XuGap.SelectedSector.flux_diff_zero
#print axioms XuGap.SelectedSector.flux_fixed
#print axioms XuGap.SelectedSector.fluxKinetic_unit
end XuGap.SelectedSector
