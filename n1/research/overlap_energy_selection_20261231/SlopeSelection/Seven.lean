import SlopeSelection.Facts
import SlopeSelection.Magnetic
import Recon.Compose.ScalarFamily

/-! The seven original leaves. All extra bounds used by the analytic
argument are discharged here. The translations to the actual ensemble
follow LatticeDag.Energy.model_good, using both original rate bounds. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

open Recon

structure Seven {fam : CouplingFamily} (S : Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  bound : Energy.PartitionBound S
  scalar : ScalarShift S l K C₁
  twist : Energy.TwistBound S
  small : Energy.SmallBoxes S (l * K)
  coupling : Energy.CouplingRate S
  shift : Energy.CouplingShift fam l K C₁
  sign : Energy.EnergyNonneg S

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem seven_of_eight (e : Recon.ScalarEstimates S l K C₁) : Seven S l K C₁ :=
  ⟨e.bound, e.scalar, e.twist, e.small, e.coupling, e.shift, e.sign⟩

theorem lattice_facts (h : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (hI : fam.lo + 4*C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W)
    (e : Seven S l K C₁) : Facts (S.model (l*K) K C₁) := by
  have size := Energy.partitionSize form partitionHolomorphic e.coupling e.bound
  have boxes := h.twoBoxes hK e.shift
  have hlK := Nat.mul_pos h.pos hK
  have V (i) : S.L i ^ 4 = ((3 : ℝ) ^ i) ^ 4 := by rw [Disk.L, h.side]
  refine {
    R := S.pos
    lo := S.lo
    hi := S.hi
    C₁ := h0
    space := hI
    kpos := hlK
    volume_one := fun i => by
      change 1 ≤ S.L i ^ 4
      rw [V]
      exact one_le_pow₀ (one_le_pow₀ (by norm_num))
    volume_step := fun i => by
      change 2 * S.L i ^ 4 ≤ S.L (i + l*K) ^ 4
      rw [V, V, pow_add, mul_pow, mul_comm]
      have a : (3 : ℝ)^1 ≤ 3^(l*K) := pow_le_pow_right₀ (by norm_num) hlK
      exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (2 : ℝ) ≤ (3^1)^4)
        (pow_le_pow_left₀ (by norm_num) a _)) (by positivity)
    size := size
    point := Recon.OnePt.onePoint h hK h0 hI size e.twist e.small e.shift e.scalar
    magnetic := magnetic_point h hK h0 hI size e.small e.shift e.scalar
    coupling := e.coupling
    real i N δ hδ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change (S.F i N δ).im = 0; rw [S.F_eq i N δ hδ, Complex.ofReal_im]
      · rw [model_F S hδ]; exact mul_pos (Real.exp_pos _) (ZA_eq fam δ i N).1
      · change (S.FP i N δ).im = 0; rw [S.FP_eq i N δ hδ, Complex.ofReal_im]
      · rw [model_FP S hδ]; exact mul_nonneg (Real.exp_pos _).le (Recon.fluxNonneg ((fam.tr δ).lattice i N) _ ((fam.tr δ).β_nonneg i N))
      · change (S.b i N δ).im = 0; rw [S.b_eq i N δ hδ, Complex.ofReal_im]
    ratio i N δ hδ := by
      rw [model_rat S hδ, model_F S hδ, model_FP S hδ, mul_div_mul_left _ _ (Real.exp_pos _).ne', (ZA_eq fam δ i N).2]
      rfl
    twist i δ hδ ε hε := (e.twist i δ hδ ε hε).mono fun N hN => by rwa [model_F S hδ, model_FP S hδ]
    rate := by
      obtain ⟨c, hc, C, H⟩ := fam.rate
      refine ⟨c, hc, C, fun i N x hx y hy hxy => ?_⟩
      change c * (y-x) ≤ (S.b i N y).re - (S.b i N x).re ∧
        (S.b i N y).re - (S.b i N x).re ≤ C*(y-x)
      rw [S.b_eq i N x hx, S.b_eq i N y hy]
      exact H i N x hx y hy hxy
    same i N := ratio_congr (boxes.size i N)
    shift i N δ hδ := by
      have hl : fam.lo + C₁ ≤ δ := hδ.1
      obtain ⟨δ', h', e⟩ := boxes.coupling i N δ hδ
      have h1 : δ ∈ fam.I := ⟨by linarith, hδ.2⟩
      have h2 : δ' ∈ fam.I := ⟨by linarith [h'.1], h'.2.trans hδ.2⟩
      refine ⟨δ', h', ?_⟩
      change (S.b (i + l*K) N δ).re = (S.b i (N + K) δ').re
      rw [S.b_eq _ _ δ h1, S.b_eq _ _ δ' h2, Complex.ofReal_re, Complex.ofReal_re, e]
    sign T ε hε := (e.sign T ε hε).mono fun i hi δ hδ c hc H r v a =>
      hi δ hδ c hc H r v (model_at S hδ a) }

end SlopeSelection

#print axioms SlopeSelection.seven_of_eight
#print axioms SlopeSelection.lattice_facts
