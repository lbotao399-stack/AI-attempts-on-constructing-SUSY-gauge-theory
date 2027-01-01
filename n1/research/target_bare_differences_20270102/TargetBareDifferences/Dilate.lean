import TargetBareDifferences.Edges

/-! Keep the middle bond in each dilated edge. Tag stars cannot touch these bonds. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

def hub (t : Point) : Point := 1 + (3 : ℤ) • t

def scaled (x : Point) : Point := hub (x - 1)

def middle (e : Edge) : Edge := (scaled e.1 + Pi.single e.2 1, e.2)

theorem hub_inj : Function.Injective hub := by
  intro t u h
  funext i
  have e := congrFun h i
  simp [hub] at e
  omega

theorem middle_inj : Function.Injective middle := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simp only [middle, Prod.mk.injEq] at h
  obtain ⟨h,rfl⟩ := h
  exact Prod.ext (sub_left_inj.mp (hub_inj (add_right_cancel h))) rfl

theorem star_residue (z : Point) (i : Fin 4) : hub z i = 1 + 3 * z i := by
  simp [hub]

theorem no_collision (e : Edge) (z : Point) : ¬incident (hub z) (middle e) := by
  rintro (h|h) <;> have t := congrFun h e.2 <;>
    simp [middle, tip, scaled, star_residue] at t <;> omega

def flag (z : Point) (a : Axis) : Edge :=
  (if a.2 then hub z - Pi.single a.1 1 else hub z, a.1)

theorem flag_iff (z t : Point) (a : Axis) : incident (hub t) (flag z a) ↔ t = z := by
  have h : hub t ≠ hub z + Pi.single a.1 1 := by
    intro e
    have b := congrFun e a.1
    simp [star_residue] at b
    omega
  have k : hub t ≠ hub z - Pi.single a.1 1 := by
    intro e
    have b := congrFun e a.1
    simp [star_residue] at b
    omega
  have inj : hub t = hub z ↔ t = z := hub_inj.eq_iff
  cases ha : a.2 <;> simp [incident, tip, flag, ha, h, k, inj]

theorem flag_out (z : Point) (a : Axis) : flag z a ∉ Set.range middle := by
  rintro ⟨e,h⟩
  exact no_collision e z (h ▸ (flag_iff z z a).mpr rfl)

theorem move_hub (M : Mat) (t : Point) : aboutOne M (hub t) = hub (M *ᵥ t) := by
  have eq : (fun i => hub t i - 1) = (3 : ℤ) • t := by
    funext i; simp [hub]
  funext i
  rw [aboutOne, eq, mulVec_smul]
  rfl

theorem move_scaled (M : Mat) (x : Point) : aboutOne M (scaled x) = scaled (aboutOne M x) := by
  rw [scaled, move_hub, scaled]
  congr 1
  funext i
  simp [aboutOne]
  rfl

theorem scaled_tip (e : Edge) :
    scaled (tip e) = scaled e.1 + (3 : ℤ) • (Pi.single e.2 1 : Point) := by
  funext i
  simp only [scaled, star_residue, Pi.sub_apply, tip, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem move_middle {M : Mat} (g : Frame M) (e : Edge) :
    moved g (middle e) = middle (moved g e) := by
  refine Prod.ext ?_ rfl
  rcases g.unit e.2 with h|h
  · simp only [moved, middle, h, if_true, BareTurned.about_step, move_scaled, fixed_col g]
  · have k : g.sign e.2 ≠ 1 := by omega
    change aboutOne M (if g.sign e.2 = 1 then _ else tip (middle e)) =
      scaled (aboutOne M (if g.sign e.2 = 1 then _ else tip e)) + Pi.single (g.perm e.2) 1
    rw [if_neg k, if_neg k, ← move_scaled, scaled_tip]
    have aux : scaled e.1 + (3 : ℤ) • (Pi.single e.2 1 : Point) =
        tip (middle e) + Pi.single e.2 1 := by
      simp only [tip, middle]; abel
    rw [aux, BareTurned.about_step, fixed_col g, h]
    funext i
    simp [Pi.single_apply]
    split <;> simp

end
end TargetBareDifferences

#print axioms TargetBareDifferences.hub
#print axioms TargetBareDifferences.scaled
#print axioms TargetBareDifferences.middle
#print axioms TargetBareDifferences.hub_inj
#print axioms TargetBareDifferences.middle_inj
#print axioms TargetBareDifferences.star_residue
#print axioms TargetBareDifferences.no_collision
#print axioms TargetBareDifferences.flag
#print axioms TargetBareDifferences.flag_iff
#print axioms TargetBareDifferences.flag_out
#print axioms TargetBareDifferences.move_hub
#print axioms TargetBareDifferences.move_scaled
#print axioms TargetBareDifferences.scaled_tip
#print axioms TargetBareDifferences.move_middle
