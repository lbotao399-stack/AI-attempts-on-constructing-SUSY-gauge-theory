import SectorGap.ZeroFamily

/-!
# Necessity with a radius buffer

Given the original estimates for any scalar on the doubled disk, every
complete zero list works on the inner disk. The coupling interval, l, K,
loss of coupling width, period map and cutoff map do not change.
-/

noncomputable section
open Metric Set LatticeGap LatticeDag.Energy
open scoped ComplexConjugate
namespace SectorGap.ZeroGrid
open FromMoments EnergyGrid

variable {fam : CouplingFamily} {d : Drive fam}

structure Outside (d : Drive fam) where
  W : ℕ → ℕ → ℂ → ℂ
  hol : ∀ i N, DifferentiableOn ℂ (W i N) (ball 0 (2*d.R))
  real : ∀ i N, ∀ x ∈ fam.I, (W i N x).im = 0

namespace Outside
variable (u : Outside d) (L : Listing d)

def data : PhysicalSector.Bare fam where
  R := 2*d.R
  pos := mul_pos two_pos d.pos
  lo := d.lo
  hi := by linarith [d.hi,d.pos]
  b := d.b
  bare := d.actual
  W := u.W
  hol := u.hol
  real := u.real

theorem bounds (cap : PartitionBound u.data.disk) (anchor : OnePoint u.data.disk) :
    L.Count ∧ L.Relative ∧ Subtraction.Close u.data.disk L.scalar.disk := by
  obtain ⟨M,h⟩ := cap
  obtain ⟨D,w⟩ := anchor
  let E := tax * (M+D)
  have t (i N : ℕ) : (L.n i N:ℝ) ≤ ((M+D)/toll) * vol fam i ∧
      ∀ z ∈ ball (0:ℂ) d.R, -(M * vol fam i) ≤ (u.W i N z).re -
        ((L.assemble i N).price.W z).re ∧ (u.W i N z).re -
        ((L.assemble i N).price.W z).re ≤ E * vol fam i - M * vol fam i := by
    have s : ∀ z ∈ ball (0:ℂ) d.R, u.W i N (conj z) = conj (u.W i N z) :=
      fun _ hz => SymmetricLog.symmetric d.lo fam.lt d.hi ((u.hol i N).mono d.sub)
        (u.real i N) hz
    obtain ⟨y,hy,low⟩ := w i N
    change |y| ≤ 2*d.R/8 at hy
    have q := (L.assemble i N).cost d.pos (d.ordinary i N) (u.hol i N) s
      (M := M * vol fam i) (D := D * vol fam i)
      (fun z hz => (h i N z hz).1) ⟨y,by linarith,low⟩
    rw [← add_mul,← mul_assoc tax,← div_mul_eq_mul_div] at q
    exact q
  refine ⟨⟨(M+D)/toll,fun i N => (t i N).1⟩,⟨E,fun i N => ?_⟩,
    ⟨|M| + |E|,fun x hx i N => ?_⟩⟩
  · apply (L.per_box i N E).mpr
    intro z hz
    exact (L.assemble i N).spend (W := u.W i N) (P := d.P i N)
      ((t i N).2 z hz).2 (h i N z (d.sub hz)).2
  · have r := (t i N).2 x (inside L.scalar.disk hx)
    have m := mul_le_mul_of_nonneg_right (le_abs_self M) (vol_pos fam i).le
    have b := mul_le_mul_of_nonneg_right (neg_le_abs M) (vol_pos fam i).le
    have e := mul_le_mul_of_nonneg_right (le_abs_self E) (vol_pos fam i).le
    have n := mul_nonneg (abs_nonneg E) (vol_pos fam i).le
    change |(u.W i N x).re - ((L.assemble i N).price.W x).re| ≤ (|M| + |E|) * vol fam i
    rw [abs_le]
    constructor <;> linarith [r.1,r.2]

theorem inherit_tests {l K : ℕ} {C : ℝ}
    (h : Local u.data.disk l K C) (f : FluxNonneg) :
    L.Base l K C ∧ L.Checks := by
  obtain ⟨c,r,b⟩ := u.bounds L h.bound h.point
  have rate : d.Rate := by
    obtain ⟨M,t⟩ := h.coupling
    exact ⟨M,fun i N z hz => (t i N).2 z (d.sub hz)⟩
  have cap := partitionSize u.data.formulas Recon.partitionHolomorphic h.coupling h.bound
  have new := partitionSize L.scalar.formulas Recon.partitionHolomorphic
    (L.rate_iff.mp rate) (L.relative_iff.mp r)
  exact ⟨⟨c,r,(L.small_iff _).mpr (b.small h.small),rate,h.shift⟩,
    L.checks_iff.mpr ((b.tests cap new h.coupling (L.rate_iff.mp rate) f).mp h.tests)⟩

end Outside
end SectorGap.ZeroGrid

#print axioms SectorGap.ZeroGrid.Outside.bounds
#print axioms SectorGap.ZeroGrid.Outside.inherit_tests
