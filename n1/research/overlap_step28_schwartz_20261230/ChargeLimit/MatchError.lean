import ChargeLimit.ProbeCoefficient
import ChargeLimit.SignedOperator
import ChargeLimit.SignedRates

/-! Exact equality of the two coefficient errors, and a uniform cubic estimate for the difference of their secant errors. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

open Gibbs (m m_pos)
open Fluctuation (shift signedShift rateShift signedRateShift gaugeForm signedForm pf)
open Laplace.Probe (extent m_one length_le)
open Chart.Coordinates (total_small total_nonneg)
open ComplexLink (length_norm length_scale length_sq length_nonneg)
variable {N : ℕ+} {β r R δ a s t u C K B : ℝ} {c : SU2 → ℝ} {A : Tree.Links N}


def drift (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) :=
  shift β c (Tree.lift A) A - gaugeForm c N A A / 2

def gauge (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (t : ℝ) :=
  rateShift β c (Tree.lift A) t - gaugeForm c N A A / 2

def signed (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (t : ℝ) :=
  signedRateShift β c (Tree.lift A) t - signedForm c N A A / 2

lemma cancellation (hc : IsCutoff c) (hb : 0 < β) (A : Tree.Links N) :
    signedShift β c (Tree.lift A) A - signedForm c N A A / 2 = drift β c A := by
  rw [Fluctuation.signed_value hc (Thermal.Model.lifted A) (Tree.lifted A) hb,drift]
  have he := fermion_eq hc A
  rw [fermion,sub_apply,sub_apply] at he
  linarith only [he]

lemma short (hr : 0 < r) (h : |t| * ComplexLink.length A < Real.sqrt r) :
    t^2 * Forest.mass A < r := by
  have ht := pow_lt_pow_left₀ h (mul_nonneg (abs_nonneg _) (length_nonneg _)) (by decide : (2:ℕ)≠0)
  rwa [mul_pow,sq_abs,length_sq,Real.sq_sqrt hr.le] at ht

lemma chord {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {N : ℕ+} (A : Tree.Links N) (t : ℝ),
      |t| * ComplexLink.length A < r → Forest.linkSq Force.chord (Tree.lift A t) < ρ := by
  obtain ⟨δ,hδ,hh⟩ := total_small hρ zero_lt_one
  refine ⟨Real.sqrt δ,Real.sqrt_pos.mpr hδ,fun {N} A t ht => ?_⟩
  have hx := short hδ ht
  rw [← Chart.Coordinates.total_smul] at hx
  have hv := (hh _ hx).2.2
  rwa [Gibbs.ray] at hv

theorem split (hc : IsCutoff c) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ β : ℝ, 0 < β → ∀ {N : ℕ+} (A : Tree.Links N)
    (t : ℝ), t ≠ 0 → |t| * ComplexLink.length A < r → 0 < pf (Tree.lift A t) →
    |gauge β c A t - signed β c A t| ≤
      C * (|t| * ComplexLink.length A) * ComplexLink.length A ^ 2 := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  obtain ⟨r,hr,hh⟩ := chord T.radius_pos
  obtain ⟨δ,C,hδ,hC,h⟩ := Massless.rate
  refine ⟨min r (Real.sqrt δ),C,lt_min hr (Real.sqrt_pos.mpr hδ),hC,?_⟩
  intro β hb N A t ht hx hp
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hx
  have he := fermion_eq hc A
  rw [fermion,sub_apply,sub_apply] at he
  rw [gauge,signed,Fluctuation.signed_rate T (hh _ _ hx) hp hb,length_sq]
  convert h A t ht (short hδ hy) using 2
  linarith only [he]

end ChargeLimit.Saddle.Matching
