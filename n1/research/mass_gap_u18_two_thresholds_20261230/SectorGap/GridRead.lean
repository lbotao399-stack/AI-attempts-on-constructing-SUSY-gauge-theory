import SectorGap.Chords
import SectorGap.Mesh
import SectorGap.Weighted
import Recon.Proof.EnergyLimit
import Recon.Proof.Montel

/-!
# The finite grid reads the magnetic and antiperiodic partition functions

No selection, continuum functional, or sign of a log derivative is data.
We use Recon.Family.logDeriv_of_comp, which does not depend on Model.Good.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.EnergyGrid

variable {fam : CouplingFamily} {S : Disk fam} {i N : ℕ} {x : ℝ}

abbrev v (S : Disk fam) (i : ℕ) := S.L i ^ 4
abbrev a (S : Disk fam) (i N : ℕ) (x : ℝ) := (S.F i N x).re
abbrev p (S : Disk fam) (i N : ℕ) (x : ℝ) := (S.FP i N x).re
abbrev db (S : Disk fam) (i N : ℕ) (x : ℝ) := (deriv (S.b i N) x).re

def cross (V A P A' P' b' : ℝ) : ℝ :=
  -(3 / (4 * Real.pi ^ 2)) * ((P' * A - P * A') / b') / V

def sample (S : Disk fam) (i N k : ℕ) : Reading :=
  let x := node fam.lo fam.hi N k
  let y := node fam.lo fam.hi N (k+1)
  ⟨x,a S i N x,p S i N x,cross (v S i) (a S i N x) (p S i N x)
    (chord (S.F i N) x y) (chord (S.FP i N) x y) (chord (S.b i N) x y)⟩

def Test (S : Disk fam) (i : ℕ) (η s C : ℝ) : Prop :=
  VanishesAbove (fun N k => residual fam.lo fam.hi (v S i) η s C (sample S i N k))

def Twist (S : Disk fam) : Prop :=
  ∀ i, VanishesAbove (fun N k => (sample S i N k).p - (sample S i N k).a)

/-- All samples in the first inequality use one cutoff and two adjacent
real couplings. The upper constant is fixed before the period. -/
structure Tests (S : Disk fam) : Prop where
  twist : Twist S
  magnitude : ∀ η > 0, ∃ C > 0, ∀ i, Test S i η 1 C ∧ Test S i η (-1) C
  lower : ∀ ε > 0, ∀ᶠ i in atTop, Test S i 1 (-1) ε

theorem volume (S : Disk fam) (i : ℕ) : 0 < v S i :=
  pow_pos (side_pos _ i) 4

theorem inside (S : Disk fam) {x : ℝ} (hx : x ∈ fam.I) :
    (x:ℂ) ∈ Metric.ball (0:ℂ) S.R := by
  rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (S.lo.trans hx.1)]
  linarith [hx.2,S.hi,S.pos]

theorem a_eq (S : Disk fam) (hx : x ∈ fam.I) (i N : ℕ) :
    a S i N x = Real.exp (-S.w x i N) * ZA fam x i N := by
  rw [a,S.F_eq i N x hx,Complex.ofReal_re]

theorem p_eq (S : Disk fam) (hx : x ∈ fam.I) (i N : ℕ) :
    p S i N x = Real.exp (-S.w x i N) * ZP fam x i N := by
  rw [p,S.FP_eq i N x hx,Complex.ofReal_re]

theorem a_pos (S : Disk fam) (hx : x ∈ fam.I) (i N : ℕ) : 0 < a S i N x := by
  rw [a_eq S hx]
  exact mul_pos (Real.exp_pos _) (ZA_eq fam x i N).1

theorem p_nonneg (S : Disk fam) (flux : FluxNonneg) (hx : x ∈ fam.I) (i N : ℕ) :
    0 ≤ p S i N x := by
  rw [p_eq S hx]
  exact mul_nonneg (Real.exp_pos _).le
    (flux ((fam.tr x).lattice i N) _ ((fam.tr x).β_nonneg i N))

theorem ratio_eq (S : Disk fam) (hx : x ∈ fam.I) (i N : ℕ) :
    ratio ((fam.tr x).size i N) ((fam.tr x).β i N) = p S i N x / a S i N x := by
  rw [p_eq S hx,a_eq S hx,mul_div_mul_left _ _ (Real.exp_pos _).ne',(ZA_eq fam x i N).2]
  rfl

/-- The exact identity at fixed coupling before taking a subsequence. -/
theorem energy_cross (size : PartitionSize S) (rate : CouplingRate S)
    (hx : x ∈ Ioo fam.lo fam.hi) (hp : 0 < p S i N x) (hd : 0 < db S i N x) :
    energy (fam.tr x) i N =
      cross (v S i) (a S i N x) (p S i N x)
        (deriv (S.F i N) x).re (deriv (S.FP i N) x).re (db S i N x) /
        (a S i N x * p S i N x) := by
  have h := Ioo_subset_Icc_self hx
  have ha := a_pos S h i N
  have m := inside S h
  obtain ⟨_,hs⟩ := size
  obtain ⟨_,hb⟩ := rate
  have hd' : HasStrictDerivAt (fun t : ℝ => (S.b i N t).re) (db S i N x) x :=
    ((((hb i N).1.analyticAt (Metric.isOpen_ball.mem_nhds m)).contDiffAt
      (n := 1)).hasStrictDerivAt le_rfl).real_of_complex
  have eq : ∀ᶠ t : ℝ in 𝓝 x, ratio ((fam.tr fam.lo).size i N) (S.b i N t).re =
      p S i N t / a S i N t := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    rw [S.b_eq i N t ht,Complex.ofReal_re,ratio_congr (size_common fam fam.lo t i N),
      ratio_eq S ht]
  have u := Recon.Family.logDeriv_of_comp hd' hd.ne'
    ((Recon.FamLim.deriv_re (hs i N).2.1 m).div
      (Recon.FamLim.deriv_re (hs i N).1 m) ha.ne') eq
  rw [← model_en S (k := 0) (K := 0) (C₁ := 0) h]
  change -(3 / (4 * Real.pi ^ 2)) * logDeriv (ratio ((fam.tr fam.lo).size i N))
    (S.b i N x).re / v S i = _
  rw [u]
  have hv := volume S i
  unfold cross
  change -(3 / (4 * Real.pi ^ 2)) *
    ((((deriv (S.FP i N) x).re * a S i N x - p S i N x * (deriv (S.F i N) x).re) /
      a S i N x ^ 2 * (db S i N x)⁻¹) / (p S i N x / a S i N x)) / v S i = _
  field_simp
  <;> ring

end SectorGap.EnergyGrid
#print axioms SectorGap.EnergyGrid.ratio_eq
#print axioms SectorGap.EnergyGrid.energy_cross
