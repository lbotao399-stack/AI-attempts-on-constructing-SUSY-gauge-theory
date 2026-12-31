import Recon.Proof.OnePoint
import Recon.Proof.FluxNonneg

/-! The magnetic analogue of Recon.OnePt.onePoint. Its three-lines
induction and constants are adapted from Recon/Proof/OnePoint.lean.
Here the original small boxes start the induction directly, and equal
bare coupling at equal size identifies the magnetic partition. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag.Energy XuGap.ActualFiniteSU2OverlapU01
open Recon Recon.OnePt

variable {fam : CouplingFamily} {S : Disk fam} {l K : ℕ} {C₁ : ℝ}

theorem p_nonneg (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) : 0 ≤ ZP fam δ i N :=
  Recon.fluxNonneg ((fam.tr δ).lattice i N) _ ((fam.tr δ).β_nonneg i N)

theorem norm_FP {δ : ℝ} (h : δ ∈ fam.I) (i N : ℕ) :
    ‖S.FP i N δ‖ = Real.exp (-S.w δ i N) * ZP fam δ i N := by
  rw [S.FP_eq i N δ h, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (p_nonneg fam δ i N))]

theorem magnetic_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (β : ℝ) :
    Magnetic.vacuum n β 0 = Magnetic.vacuum m β 0 := by
  subst h
  rfl

theorem same_ZP {j : ℕ} (h : Lattices fam j l) (hK : 0 < K)
    (shift : CouplingShift fam l K C₁) {δ δ' : ℝ} (i N : ℕ)
    (e : (fam.tr δ).β (i + l * K) N = (fam.tr δ').β i (N + K)) :
    ZP fam δ (i + l * K) N = ZP fam δ' i (N + K) := by
  have size : (fam.tr δ).size (i + l * K) N = (fam.tr δ').size i (N + K) :=
    (size_common fam δ fam.lo _ _).trans
      (((h.twoBoxes hK shift).size i N).trans (size_common fam fam.lo δ' _ _))
  unfold ZP
  rw [e, magnetic_congr size]

def MagneticPoint (S : Disk fam) : Prop :=
  ∃ A : ℝ, ∀ i N, ∃ y ∈ fam.I, Real.exp (-(A * S.L i ^ 4)) ≤ ‖S.FP i N y‖

theorem magnetic_point {j : ℕ} (h : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi) (size : PartitionSize S)
    (small : SmallBoxes S (l * K)) (shift : CouplingShift fam l K C₁) (scalar : ScalarShift S l K C₁) : MagneticPoint S := by
  obtain ⟨M₀, hM₀⟩ := size
  obtain ⟨η₀, hη₀⟩ := scalar
  have hlK : 0 < l * K := Nat.mul_pos h.pos hK
  have R0 := S.pos
  have lo0 := S.lo
  have hiR := S.hi
  obtain ⟨m, hm⟩ : ∃ m, m = (fam.lo + fam.hi) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (fam.hi - fam.lo) / 2 - C₁ := ⟨_, rfl⟩
  have hmI : m ∈ fam.I := ⟨by linarith, by linarith⟩
  obtain ⟨A₀, hm₀⟩ := small
  let c := Real.exp (-A₀)
  have hc : 0 < c := Real.exp_pos _
  have first (i) (hi : i < l*K) (N) : c ≤ ‖S.FP i N m‖ := by
    rw [norm_FP hmI]
    exact hm₀ i hi N _ hmI
  set M := max M₀ 0
  set η := max η₀ 0
  set A := max (-Real.log c) (4 * (M + η) + 1) with hA
  have M0 : 0 ≤ M := le_max_right _ _
  have η0 : 0 ≤ η := le_max_right _ _
  have A1 : 4 * (M + η) + 1 ≤ A := le_max_right _ _
  have V : ∀ i, S.L i ^ 4 = ((3 : ℝ) ^ i) ^ 4 := fun i => by rw [Disk.L, h.side]
  have V1 : ∀ i, 1 ≤ S.L i ^ 4 := fun i => by rw [V]; exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have VQ : ∀ i, 81 * S.L i ^ 4 ≤ S.L (i + l * K) ^ 4 := fun i => by
    rw [V, V, pow_add, mul_pow, mul_comm]
    have : (3 : ℝ) ^ 1 ≤ 3 ^ (l * K) := pow_le_pow_right₀ (by norm_num) hlK
    have : ((3 : ℝ) ^ 1) ^ 4 ≤ (3 ^ (l * K)) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
    have p : (0 : ℝ) ≤ (3 ^ i) ^ 4 := by positivity
    nlinarith
  suffices H : ∀ i N, ∃ y : ℝ, |y - m| ≤ r ∧ Real.exp (-(A * S.L i ^ 4)) ≤ ‖S.FP i N y‖ by
    refine ⟨A, fun i N => ?_⟩
    obtain ⟨y, hy, e⟩ := H i N
    obtain ⟨b1, b2⟩ := abs_le.1 hy
    exact ⟨y, ⟨by linarith, by linarith⟩, e⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro N
  rcases lt_or_le i (l * K) with hi | hi
  · refine ⟨m, by rw [sub_self, abs_zero]; linarith, le_trans ?_ (first i hi N)⟩
    rw [← Real.le_log_iff_exp_le hc]
    have := V1 i
    have : -Real.log c ≤ A := le_max_left _ _
    nlinarith
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨δ', hδ', e'⟩ := ih i' (by omega) (N + K)
    obtain ⟨b1, b2⟩ := abs_le.1 hδ'
    obtain ⟨δ, hδ, eβ⟩ := reach shift h0 i' N (δ' := δ') ⟨by linarith, by linarith⟩
    have hδI : δ ∈ fam.I := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hδ'I : δ' ∈ fam.I := ⟨by linarith, by linarith⟩
    -- the lower bound at `δ`
    have low : Real.exp (-(η * S.L (i' + l * K) ^ 4 + A * S.L i' ^ 4)) ≤ ‖S.FP (i' + l * K) N δ‖ := by
      have s := hη₀ i' N δ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ δ' ⟨by linarith [hδ.2], hδ.1⟩ eβ
      have s' : S.w δ (i' + l * K) N ≤ S.w δ' i' (N + K) + η * S.L (i' + l * K) ^ 4 :=
        s.trans (by gcongr; exact le_max_left _ _)
      rw [norm_FP hδ'I] at e'
      rw [norm_FP hδI, same_ZP h hK shift i' N eβ]
      calc _ = Real.exp (-(η * S.L (i' + l * K) ^ 4)) * Real.exp (-(A * S.L i' ^ 4)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(η * S.L (i' + l * K) ^ 4)) * (Real.exp (-S.w δ' i' (N + K)) * ZP fam δ' i' (N + K)) := by gcongr
        _ = Real.exp (-(S.w δ' i' (N + K) + η * S.L (i' + l * K) ^ 4)) * ZP fam δ' i' (N + K) := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (p_nonneg fam δ' _ _)
    by_contra hcon
    have con : ∀ y : ℝ, |y - m| ≤ r → ‖S.FP (i' + l * K) N y‖ < Real.exp (-(A * S.L (i' + l * K) ^ 4)) := fun y hy =>
      not_le.1 fun h => hcon ⟨y, hy, h⟩
    have W1 := V1 (i' + l * K)
    have W2 := VQ i'
    set W := S.L (i' + l * K) ^ 4
    have up := three_lines (D := S.FP (i' + l * K) N) (R := S.R) (m := m) (r := r) (b := Real.exp (-(A * W))) (B := Real.exp (M * W)) (hM₀ _ N).2.1
      (by linarith) (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith))
      (fun z hz => ((hM₀ _ N).2.2 z hz).2.trans (Real.exp_le_exp.2 (by gcongr; exact le_max_left _ _)))
      (fun y hy => (con y hy).le) (x := δ) (abs_le.2 ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at up
    have := Real.exp_le_exp.1 (low.trans up)
    nlinarith

end SlopeSelection

#print axioms SlopeSelection.p_nonneg
#print axioms SlopeSelection.norm_FP
#print axioms SlopeSelection.magnetic_congr
#print axioms SlopeSelection.same_ZP
#print axioms SlopeSelection.magnetic_point
