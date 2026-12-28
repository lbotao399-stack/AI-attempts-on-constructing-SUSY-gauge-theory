import SlaterFrame

/-!
# One original signed overlap with no division on singular fields
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}
open Matrix
variable {m : ℕ} {Z : Reading d m}

def markedEntry (Z : Reading d m) (l : List (Fields n)) (w : List (Source n)) :=
  ⟪filled (l++columns Z.R),letters (initialLetter d) w (filled (graphColumns Z))⟫_ℂ

theorem marked_factor (o : Ordered Z) (T : BandSlope d) (l : List (Fields n))
    (p : ∀ v ∈ l, v ∈ physicalPlus n) (w : List (Source n)) :
    markedEntry Z l w = Z.D.det *
      ⟪filled (columns Z.R),strip l (letters (finalLetter T) w (filled (columns Z.R)))⟫_ℂ := by
  have t : ∀ v ∈ l++columns Z.R, v ∈ physicalPlus n := by
    intro v hv
    exact (List.mem_append.mp hv).elim (p _) (right_plus o _)
  rw [markedEntry,physical_bra T (graph_transport Z T) w _ t,map_smul,
    inner_smul_right,strip_inner]

theorem marked_bound (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (l : List (Fields n)) (a : allowed d l) (four : l.length = 4)
    (w : List (Source n)) :
    ‖markedEntry Z l w‖ ≤ Z.D.det.re *
      (zeroCost D B d.A^4*(n:ℝ)⁻¹^8*(wholeLetter d D s+4)^w.length*wordSize w) := by
  obtain ⟨T⟩ := band_slope g d q
  have y := marked_factor o T l (fun v hv => (a v hv).1.2) w
  rw [←strip_inner] at y
  rw [y,norm_mul,reading_sign Z o,Complex.ofReal_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  by_cases e : Z.D.det = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left
    (conjugated_four p h g d q T _ (right_filled o) (right_clear e) l a four w)
    (norm_nonneg _)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.marked_factor
#print axioms XuGap.MagneticGrid.marked_bound
