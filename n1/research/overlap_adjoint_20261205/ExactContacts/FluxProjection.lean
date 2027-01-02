import ExactContacts.FluxRadius
import ExactContacts.TraceDensity

/-! # Translate the spectral pair entry, including equal sites and distinct colours -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

variable (b : Geometry) (d : Fin 4 → ℤ) (β : ℝ) (A : Config b.n)

theorem entry_value {p q : Point b.n} (h : p ≠ q) :
    linkEntry β p q A = Magnetic.gaugeDensity β A *
      (gaussian (charge * Magnetic.overlap A) (mark p * mark q)).re := by
  rw [linkEntry,gauge_eq]
  by_cases z : Magnetic.gaugeDensity β A = 0
  · rw [z,zero_mul,zero_mul]
  rw [native_entry b ((gauge_eq β A).trans_ne z),spectral_pair b z h,Complex.ofReal_re]

theorem entry_move (x y : Site b.n) (a c : Fin 3) :
    linkEntry β (x,a) (y,c) (move d A) =
      linkEntry β (shiftSite d x,a) (shiftSite d y,c) A := by
  by_cases h : (x,a) = (y,c)
  · simp only [Prod.mk.injEq] at h
    rw [h.1,h.2,linkEntry,linkEntry,pair_repeat,pair_repeat,mul_zero,mul_zero]
  have u : (shiftSite d x,a) ≠ (shiftSite d y,c) := by
    simpa only [Ne,Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq] using h
  rw [entry_value b β _ h,entry_value b β _ u,move_density,marks_move b.even]

theorem trace_move (x : Site b.n) :
    traceDensity β x (move d A) = traceDensity β (shiftSite d x) A := by
  rw [trace_density b,trace_density b]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← Equiv.sum_comp ((shiftSite d).prodCongr (Equiv.refl (Fin 3)))]
  exact Finset.sum_congr rfl fun ⟨y,c⟩ _ => entry_move b d β A x y a c

theorem sector_move : sectorDensity β (move d A) = sectorDensity β A := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← sector_density b,←sector_density b]
  conv_rhs => rw [← Equiv.sum_comp (shiftSite d)]
  exact Finset.sum_congr rfl fun x _ => trace_move b d β A x

end ExactContacts.FluxShift
