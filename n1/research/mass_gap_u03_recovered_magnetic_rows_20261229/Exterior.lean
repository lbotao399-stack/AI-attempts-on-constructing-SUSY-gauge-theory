import Recovered.Pieces

/-! No shell leaves mass on coincident periodic sites, including opposite edges of the box. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)


def ShellSelection.exterior := Measure.sum Z.piece

theorem ShellSelection.hears (a : Z.stays) (k : ℕ) {h : C(PairBox,ℝ)}
    (e : shell k*h = 0) : (∫ x, h x ∂Z.piece k) = 0 := by
  have j := Z.shell_limit a k h
  simp only [e,map_zero] at j
  exact tendsto_nhds_unique j tendsto_const_nhds

theorem ShellSelection.silent (a : Z.stays) (k : ℕ) {h : C(PairBox,ℝ)}
    (e : shell k*h = 0) : ∀ᵐ x ∂Z.piece k, h x = 0 := by
  letI := Z.finite k
  let j : C(PairBox,ℝ) := ⟨fun x => |h x|,h.continuous.abs⟩
  have r : shell k * j = 0 := by
    ext x
    change shell k x * |h x| = 0
    rw [←abs_of_nonneg (show 0 ≤ shell k x from shell_pos k x),←abs_mul]
    have v : shell k x * h x = 0 := DFunLike.congr_fun e x
    rw [v,abs_zero]
  have q := (integral_eq_zero_iff_of_nonneg (f:=j)
    (fun x => abs_nonneg _) (j.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mp (Z.hears a k r)
  filter_upwards [q] with x i
  exact abs_eq_zero.mp i

theorem ShellSelection.off (a : Z.stays) (k : ℕ) : ∀ᵐ x ∂Z.piece k, x ∈ distinctSites := by
  have t : shell k*(1-mask (2*(k+1))) = 0 := by rw [mul_sub,mul_one,shell_inside,sub_self]
  filter_upwards [Z.silent a k t] with x h
  have i : mask (2*(k+1)) x = 1 := (sub_eq_zero.mp h).symm
  exact mask_supported _ (subset_tsupport _ (ne_of_eq_of_ne i one_ne_zero))

theorem ShellSelection.no_contact (a : Z.stays) : ∀ᵐ x ∂Z.exterior, x ∈ distinctSites :=
  Measure.ae_sum_iff.mpr (Z.off a)

theorem price_free {h : C(PairBox,ℝ)}
    (e : ∀ i ≥ k, mask i*h = h) (l : ℕ) (u : k ≤ l) : shell l*h = 0 := by
  rw [shell,sub_mul,e _ (u.trans (Nat.le_succ _)),e _ u,sub_self]

#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.exterior
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.hears
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.silent
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.off
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.no_contact
#print axioms XuGap.MagneticGrid.Recovered.price_free

end XuGap.MagneticGrid.Recovered
end
