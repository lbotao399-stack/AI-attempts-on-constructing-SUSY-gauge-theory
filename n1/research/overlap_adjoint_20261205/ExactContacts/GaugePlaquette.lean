import ExactContacts.GaugeAction

/-!
# Gauge invariance through simultaneous seam crossings
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open LatticeMove (plaq plaquette_eq weight_conj)
variable (g : Site n → SU2) (A : Config n)

theorem crossing_plaq (x : Site n) (i j : Fin 4) (d : i ≠ j) :
    unitaryLink (plaq (seam A) x i j) = crossing (wind x i) (wind x j) * coverSquare A x i j := by
  apply Units.ext
  change fundamental (plaq (seam A) x i j) = _
  rw [← plaquette_eq,plaquette_conversion A x i j d]

theorem square_move (x : Site n) (i j : Fin 4) (d : i ≠ j) :
    coverSquare (gaugeMove g A) x i j =
      unitaryLink (g x) * coverSquare A x i j * (unitaryLink (g x))⁻¹ := by
  apply mul_left_cancel (a:=crossing (wind x i) (wind x j))
  have h : unitaryLink (g x)⁻¹ = (unitaryLink (g x))⁻¹ := Units.ext rfl
  rw [← crossing_plaq _ _ _ _ d,seam_plaq,unitary_product,unitary_product,h,
    ← mul_assoc,← mul_assoc,crossing_center _ _ (unitaryLink (g x)),mul_assoc _ (crossing _ _),
    ← crossing_plaq A _ _ _ d]

theorem gauge_invariant (β : ℝ) :
    Magnetic.gaugeDensity β (gaugeMove g A) = Magnetic.gaugeDensity β A := by
  unfold Magnetic.gaugeDensity
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun j _ => ?_
  split
  next h =>
    rw [square_eq,square_eq,square_move g A _ _ _ h.ne]
    exact weight_conj β (g x) (special _ (cover_special A x i j))
  rfl

theorem twisted_invariant (β : ℝ) :
    twistedGauge β (gaugeMove g A) = twistedGauge β A := by
  rw [gauge_eq,gauge_eq,gauge_invariant]

end ExactContacts.Marked
