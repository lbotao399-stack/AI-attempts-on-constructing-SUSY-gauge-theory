import XuGap.Sprint80Cutoff
import XuGap.Sprint80Selection
import XuGap.OriginalU05PeriodicComplement851

/-! # The actual trace normalization used by both readings

A partition of unity can change with the localization scale q. The limit
of the comparison is a current identity, not equality at finite q.
-/

noncomputable section
open Set Filter Topology
namespace XuGap.Sprint80

abbrev Spin := Fin 4 → Fin 2 → Fin 2 → ℂ

namespace Boxes
variable (B : Boxes)

/-- The data are at fixed period after the cutoff limit. The integration
variables for the test functions have already been summed. -/
structure Ward (t : Spin) (i l : ℕ) (x m a : ℝ) where
  pos : 0 < a
  Jq : ℕ → Finset ℕ
  χ : ℕ → ℕ → ℝ
  periodic : ℕ → ℕ → Spin
  complement : ℕ → ℕ → Spin
  physical : ℕ → ℕ → Spin
  Θ : Fin 4 → Fin 4 → ℝ
  partition : ∀ q, (∑ j ∈ Jq q, χ q j) = vol i
  conserved : ∀ q j, j ∈ Jq q → ∀ μ, complement q j μ = 0
  flip : ∀ q j, j ∈ Jq q → ∀ μ, periodic q j μ = -complement q j μ
  plateau : ∀ q j, j ∈ Jq q → ∀ μ, physical q j μ = (m * χ q j) • t μ
  comparison : ∀ μ, Tendsto
    (fun q => ∑ j ∈ Jq q, (periodic q j μ - B.r i l x • physical q j μ))
    atTop (𝓝 (∑ ν, (a * Θ μ ν) • t ν))
  derivative : HasDerivAt (B.r i l) (-B.κ i l x * ∑ μ, Θ μ μ) x

namespace Ward
variable {B} {t : Spin} {i l : ℕ} {x m a : ℝ} (w : B.Ward t i l x m a)

theorem contraction (μ : Fin 4) :
    (∑ ν, (a * w.Θ μ ν) • t ν) = (-B.r i l x * m * vol i) • t μ := by
  refine tendsto_nhds_unique (w.comparison μ) ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun q => Eq.symm ?_)
  exact NativeSchwartz.originalU05PeriodicComplement851 (w.Jq q) (t μ) m (B.r i l x)
    (vol i) (w.χ q) (fun j => w.periodic q j μ) (fun j => w.complement q j μ)
    (fun j => w.physical q j μ) (w.partition q)
    (fun j hj => w.conserved q j hj μ) (fun j hj => w.flip q j hj μ)
    (fun j hj => w.plateau q j hj μ)

include w in
theorem ratioDerivative (ht : LinearIndependent ℝ t) :
    HasDerivAt (B.r i l) (-4 * B.κ i l x * vol i * (-m/a) * B.r i l x) x := by
  have hΘ := (NativeSchwartz.originalU05CurrentFluxTrace851 t ht a m (B.r i l x)
    (vol i) w.pos.ne' w.Θ w.contraction).2
  have hd := w.derivative
  rw [hΘ] at hd
  convert hd using 1
  ring

end Ward

/-- Scalar analytic inputs independent of the Ward calculation. -/
structure Analytic : Prop where
  deriv : ∀ i l x, x ∈ B.I → HasDerivAt (B.r i l) (B.dr i l x) x
  continuous : ∀ i l, ContinuousOn (B.dr i l) B.I
  le_one : ∀ i l x, x ∈ B.I → B.r i l x ≤ 1
  isolated : ∀ i l, (∃ x ∈ B.I, 0 < B.r i l x) →
    {x ∈ B.I | B.r i l x ≤ 0}.Finite
  initial : ∀ i < B.k, ∃ d : ℝ, 0 < d ∧ ∀ l x, x ∈ B.I → d ≤ B.r i l x

/-- One family of physical inputs before any period or displacement choice. -/
structure Inputs (t : Spin) where
  estimates : B.Estimates
  analytic : B.Analytic
  cutoff : B.Cutoff
  independent : LinearIndependent ℝ t
  ward : ∀ i l x, x ∈ B.I → x ∉ B.bad i l → 0 < B.r i l x →
    B.Ward t i l x (B.m i l x) (B.a i l x)

variable {B} {t : Spin}

theorem Inputs.source (d : B.Inputs t) : B.Source := by
  refine d.cutoff.source d.estimates ⟨d.analytic.deriv,d.analytic.continuous,
    d.analytic.le_one,d.analytic.isolated,d.analytic.initial,?_⟩
  intro i l x hx hn hp
  exact (d.analytic.deriv i l x hx).unique
    ((d.ward i l x hx hn hp).ratioDerivative d.independent)

theorem readingOfWard {x : ℝ} {f : ℕ → ℕ} {m a : ℕ → ℝ}
    (ht : LinearIndependent ℝ t) (w : ∀ n, B.Ward t (f n) 0 x (m n) (a n)) :
    B.Reading x f m a :=
  ⟨fun n => (w n).pos, fun n => (w n).ratioDerivative ht⟩

end Boxes
end XuGap.Sprint80

#print axioms XuGap.Sprint80.Boxes.Ward.contraction
#print axioms XuGap.Sprint80.Boxes.Ward.ratioDerivative
#print axioms XuGap.Sprint80.Boxes.Inputs.source
#print axioms XuGap.Sprint80.Boxes.readingOfWard
