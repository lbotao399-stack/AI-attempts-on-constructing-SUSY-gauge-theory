import ChargeLimit.DiskJetLog
import ChargeLimit.DiskJetSeries
import ChargeLimit.VacuumSecant
import Paper.Step24

/-! The half-logarithm on the complex disk and its exact real restriction in physical normalization. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Massless

open ComplexLink (Domain length family)
open DiskJet (Region logarithm coefficient Second)
open Thermal.Vacuum (logPf curvature)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {t : ℝ} {z : ℂ}

open scoped ComplexOrder

def value (cut : Lattice N) (A : Tree.Links N) := logarithm (family cut A)

def increment (cut : Lattice N) (A : Tree.Links N) (t : ℝ) :=
  logPf cut (Tree.lift A t) - logPf cut 1

lemma zero (cut : Lattice N) (A : Tree.Links N) : value cut A 0 = 0 := by
  simp [value,logarithm,ComplexLink.initial]

lemma real_value (D : Domain) (cut : Lattice N) (h : ComplexLink.length A * |t| < D.radius) :
    value cut A t = ↑(increment cut A t) := by
  obtain ⟨hp,he⟩ := D.physical cut h
  have h1 : 0 < (gluinoIntegral cut (trivialField N) 0 0).re :=
    (Complex.lt_def.mp (gluino_free cut)).1
  rw [value,logarithm,he,← Complex.ofReal_log (sq_nonneg _),Real.log_pow,
    Real.log_div hp.ne' h1.ne',Complex.ofReal_mul,Complex.ofReal_natCast]
  change ((2:ℂ) * ↑(increment cut A t)) / 2 = _
  ring

lemma region (D : Domain) (cut : Lattice N) (A : Tree.Links N) :
    Region (family cut A) (ComplexLink.length A) D.radius (Real.exp 1) := by
  refine ⟨ComplexLink.length_nonneg A,D.pos,fun z hz => ?_⟩
  obtain ⟨hd,_,hb⟩ := D.disk cut hz
  exact ⟨hd,hb⟩

structure Chart where
  domain : Domain
  radius : ℝ
  pos : 0 < radius
  le : radius ≤ domain.radius
  bounded : ∀ {N : ℕ+} (cut : Lattice N) (A : Tree.Links N),
    Region (value cut A) (ComplexLink.length A) radius 1

theorem uniform : Nonempty Chart := by
  obtain ⟨D⟩ := ComplexLink.exists_domain
  obtain ⟨r,hr,he,h⟩ := DiskJet.log_region D.pos
  exact ⟨⟨D,r,hr,he,fun cut A => h (region D cut A) (ComplexLink.initial cut A)⟩⟩

end ChargeLimit.Massless
