import NetSelect

/-!
# The fundamental square bound on the assigned and previously repaired edges
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {d : ℕ} {w : Fin d → ℕ}

theorem chord_mul (u v a b : SU2) : chord (u*a) (v*b) ≤ chord u v + chord a b := by
  have h : chord (v*a) (v*b) = chord a b := chord_left _ _ _
  exact (chord_triangle (u*a) (v*a) (v*b)).trans (add_le_add (chord_right_le u v a) h.le)

theorem right_cancel (u v a : SU2) : chord (u*a) (v*a) = chord u v := by
  apply le_antisymm (chord_right_le _ _ _)
  simpa using chord_right_le (u*a) (v*a) a⁻¹

theorem chord_inv (u v : SU2) : chord u⁻¹ v⁻¹ = chord u v := by
  have l : chord (u*u⁻¹) (u*v⁻¹) = chord u⁻¹ v⁻¹ := chord_left _ _ _
  rw [←l,←right_cancel _ _ v,mul_inv_cancel,one_mul,inv_mul_cancel_right,chord_symm]

theorem square_chord (a b c d a' b' c' d' : SU2) :
    chord (a*b*c⁻¹*d⁻¹) (a'*b'*c'⁻¹*d'⁻¹) ≤
      chord a a' + chord b b' + chord c c' + chord d d' := by
  have h := chord_mul (a*b*c⁻¹) (a'*b'*c'⁻¹) d⁻¹ d'⁻¹
  have g := chord_mul (a*b) (a'*b') c⁻¹ c'⁻¹
  rw [chord_inv] at h g
  linarith only [h,g,chord_mul a a' b b']

theorem square_from_fit {W : Field w} {F : Frames w} {r : ℝ} (h : fits W r F)
    {x y z t : Vertex w} {i j : Fin d}
    (a : forward i x y) (b : forward j y z) (c : forward i t z) (g : forward j x t) :
    chord (W x y * W y z * (W t z)⁻¹ * (W x t)⁻¹) 1 ≤ 4*r := by
  have e : pureLink F x y * pureLink F y z * (pureLink F t z)⁻¹ * (pureLink F x t)⁻¹ = 1 := by
    unfold pureLink
    group
  have p := square_chord (W x y) (W y z) (W t z) (W x t)
    (pureLink F x y) (pureLink F y z) (pureLink F t z) (pureLink F x t)
  rw [e] at p
  exact p.trans (by linarith only [h i x y a,h j y z b,h i t z c,h j x t g])

theorem threshold_choice (K η : ℝ) (h : 0 < η) :
    ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → 0 < C ∧ K+2 < C ∧
      4*((K+2)/(C:ℝ)) < η ∧ 4*((C:ℝ)⁻¹) < η := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (max (K+2) (4*(K+2)/η)) (4/η))
  refine ⟨a+1,?_⟩
  intro C p
  have pos : 0 < C := by omega
  have q := ha.trans_le (Nat.cast_le.mpr (show a ≤ C by omega))
  rw [max_lt_iff,max_lt_iff] at q
  have g := Nat.cast_pos (α:=ℝ) |>.mpr pos
  refine ⟨pos,q.1.1,?_,?_⟩
  · rw [←mul_div_assoc,div_lt_iff₀ g,mul_comm η]
    exact (div_lt_iff₀ h).mp q.1.2
  rw [←div_eq_mul_inv,div_lt_iff₀ g,mul_comm η]
  exact (div_lt_iff₀ h).mp q.2

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.chord_mul
#print axioms XuGap.MagneticGrid.FixedNet.right_cancel
#print axioms XuGap.MagneticGrid.FixedNet.chord_inv
#print axioms XuGap.MagneticGrid.FixedNet.square_chord
#print axioms XuGap.MagneticGrid.FixedNet.square_from_fit
#print axioms XuGap.MagneticGrid.FixedNet.threshold_choice
