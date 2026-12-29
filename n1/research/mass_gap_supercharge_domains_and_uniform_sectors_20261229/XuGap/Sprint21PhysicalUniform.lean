import XuGap.Sprint21RegisteredCut
import XuGap.PhysicalQuadratic

/-!
# Common energy test on the original continuum stress tensors

Use the native stress bracket on the unmodified tensorFamily and
tensorGrad. The final Ward passage is the same sector's energy_vanish.
There is no auxiliary derivative, smeared recurrence or terminal
projection hypothesis in this interface.
-/

noncomputable section
namespace XuGap.Sprint21
open MeasureTheory Filter Set

/-- The fields, spacetime action and Hilbert space may vary by fiber. -/
structure Physical where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  J : JointSpectrum H
  L : Type
  [group : Group L]
  [topology : TopologicalSpace L]
  ι : Type
  X : ContinuumSector J L ι
  i : TripleIndex → ι

attribute [instance] Physical.normed Physical.inner Physical.complete Physical.group Physical.topology

namespace Physical
variable (s : Physical)

/-- Expose the native closed unit band to the section-norm theorem. -/
def fiber : Fiber TripleIndex (HookIdx × TripleIndex) where
  H := s.H
  J := s.J
  hook p := s.X.tensorFamily s.i p 1
  derivative p := s.X.tensorGrad s.i p 1
  Ω := s.X.fields.vacuum
  α := List (s.X.fields.fields univ)
  word w := s.X.fields.word w
  translate x := s.J.U (splitPosition x)

theorem native_read {e : ℝ} (hu : e ≤ 1) (p : TripleIndex) :
    s.fiber.D p e = s.X.tensorFamily s.i p e :=
  physicalPoint_nested (s.X.fields.form (s.i p)) hu 0

theorem native_norm {e : ℝ} (hu : e ≤ 1) :
    magnitude s.fiber.D e = magnitude (s.X.tensorFamily s.i) e := by
  unfold magnitude
  simp_rw [s.native_read hu]

/-- Keep the full N-dependent high term from the physical bracket. -/
theorem native_quad {e K : ℝ} {m N a : ℕ} (k : ℕ)
    (he : 0 < e) (hu : e ≤ 1) (ha : 2 ≤ a) (hm : 2*m < N)
    (W : StressSystem s.X.fields s.i) (hi : ∀ p, s.X.fields.conjugate (s.i p) = s.i p)
    (growth : DyadicGrowth (s.X.tensorFamily s.i) K m) :
    Quadratic (magnitude (s.X.tensorFamily s.i)) (magnitude (s.X.tensorGrad s.i))
      e (2*allCosts 0) (4*allCosts N*K^2*4^N) a k N := by
  intro n
  obtain ⟨r,gap⟩ := schedule ha he k n
  have hr : 1 < size a k n/e := r ▸ radius_large he hu (by unfold base; omega :
    2 ≤ base k + (a-2)*n) n
  have hd : 0 ≤ band e (n+1) := le_trans (by positivity) (band_range he _).1
  have hh : band e (n+1) < band e n := sub_pos.mp (by rw [band_gap]; positivity)
  have hg := sub_pos.mpr hh
  have hK := growth.1
  have hp := zero_lt_one.trans hr
  have hv : 0 < separation a k n := by unfold separation; positivity
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
  rintro ⟨j,p⟩ _
  refine (s.X.bracket_estimate s.i j p W hi growth hd hh (band_range he n).2 hu hr hm
    (le_magnitude (s.X.tensorFamily s.i) (band e n))).trans (add_le_add ?_ ?_)
  · have hx := magnitude_nonneg (s.X.tensorFamily s.i) (band e n)
    gcongr
    exact cost_le_all _ _
  · calc
      _ ≤ 4 * allCosts N * (size a k n/e)^4 * (K*e^5 * (K*e^5)) /
          (size a k n/e * (band e n - band e (n+1)))^N := by
            gcongr
            exact cost_le_all _ _
      _ = _ := by
        rw [gap,div_pow (separation a k n)]
        field_simp
        ring

/-- The physical shell and growth constants are common upper bounds.
The native StressSystem carries the normalized ordinary charge identity. -/
structure Estimates (e S K : ℝ) (m : ℕ) : Prop where
  stress : Nonempty (StressSystem s.X.fields s.i)
  real : ∀ p, s.X.fields.conjugate (s.i p) = s.i p
  growth : DyadicGrowth (s.X.tensorFamily s.i) K m
  split : Split (magnitude (s.X.tensorFamily s.i)) (magnitude (s.X.tensorGrad s.i)) e S

theorem native_gap {e S K : ℝ} {m N a k : ℕ}
    (he : 0 < e) (hu : e ≤ 1) (hs : 0 ≤ S) (ha : 2 ≤ a)
    (hN : 25 ≤ N) (hm : 2*m < N) (hr : 24*a ≤ (a-1)*N)
    (large : ((2:ℝ)^a)^12 * S * (1 + 2*(2*allCosts 0 + 4*allCosts N*K^2*4^N)) ≤ 2^k)
    (data : s.Estimates e S K m) (start : Initial s.fiber.D e k) :
    Gap s.fiber (e/4) := by
  obtain ⟨W⟩ := data.stress
  have quad := s.native_quad k he hu ha hm W data.real data.growth
  have hc := allCosts_nonneg 0
  have ht := allCosts_nonneg N
  unfold Initial at start
  rw [s.native_norm hu] at start
  have rate := critical_rate he (by positivity) (by positivity) hs
    (magnitude_nonneg _) (magnitude_nonneg _) hN hr large data.split quad
    (by simpa only [size, Nat.mul_zero, Nat.add_zero] using start)
  have hz : ∀ p, s.X.tensorFamily s.i p (e/2) = 0 := by
    apply magnitude_zero
    refine limit_zero ha (magnitude_nonneg _ _) ?_ rate
    intro n
    exact magnitude_mono _ s.J.cut (fun x _ => (s.J.cut_band x).contraction)
      (fun p _ _ _ h => (physicalPoint_nested (s.X.fields.form (s.i p)) h 0).symm)
      (by positivity) (band_range he n).1
  have hd : 0 < e/4 := by positivity
  have hp := s.X.energy_vanish s.i data.real W.inputs hd
    (by linarith : e/4 < e/2) (by linarith) hz
  have cut := equal_cuts s.J hd (measure_empty _ _ (s.J.spectral _) hp)
  have h := s.X.vacuum_range_mass hd hp
  exact ⟨hp,cut,s.X.fields.normalized,h.1,h.2⟩

end Physical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [SigmaFinite μ]
variable {J : JointSpectrum H}

/-- One tolerance for the actual closed unit-band hook, with the original
tensor labels on every registered fiber. Only a single e is tested. -/
theorem physical_uniform (X : Λ → Physical)
    {r : Disintegration J μ (fun t => (X t).fiber)} (full : FullSections r)
    (sub : Subtractive r) (A : TripleIndex → H →L[ℂ] H)
    (acts : ∀ p, Acts r (A p) (fun t => (X t).X.tensorFamily (X t).i p 1))
    {S K : ℝ} {m a N : ℕ} (hs : 0 ≤ S)
    (ha : 2 ≤ a) (hN : 25 ≤ N) (hm : 2*m < N) (hr : 24*a ≤ (a-1)*N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      (∀ᵐ t ∂μ, (X t).Estimates e S K m) →
      magnitude (block J A) e ≤ δ * e^5 →
      (∀ᵐ t ∂μ, Gap (X t).fiber (e/4)) ∧ J.cut (e/4) = J.cut 0 ∧
      (∀ v, J.cut (e/4) v = v ↔ ∀ᵐ t ∂μ, r.sections v t ∈
        Submodule.span ℂ ({((X t).X.fields.vacuum : (X t).H)} : Set (X t).H)) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (e/4)^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (((2:ℝ)^a)^12 * S * (1 + 2*(2*allCosts 0 + 4*allCosts N*K^2*4^N)))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨1 / (((2:ℝ)^k)^5 * ((2:ℝ)^(base k))^12), by positivity, ?_⟩
  intro e he hu data small
  have cut := cut_action sub e
  have action : ∀ p, Acts r (block J A p e) (fun t => (X t).fiber.D p e) :=
    fun p => (cut.mul (acts p)).mul cut
  have hs' := (hook_norm_iff full A e action (by positivity)).mp small
  have gap : ∀ᵐ t ∂μ, Gap (X t).fiber (e/4) := by
    filter_upwards [data,hs'] with t ht h
    refine (X t).native_gap he hu hs ha hN hm hr hk.le ht ?_
    unfold Initial
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using h
  exact ⟨gap,mixture_at r (by positivity) gap⟩

end XuGap.Sprint21

#print axioms XuGap.Sprint21.Physical.native_read
#print axioms XuGap.Sprint21.Physical.native_norm
#print axioms XuGap.Sprint21.Physical.native_quad
#print axioms XuGap.Sprint21.Physical.native_gap
#print axioms XuGap.Sprint21.physical_uniform
