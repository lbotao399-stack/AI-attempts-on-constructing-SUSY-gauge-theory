import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
noncomputable section
/-- Select a single lower cutoff before the integer block L is chosen.
The three original pre-reserve numerators, original affected fine
price and original square threshold are all fixed at this point.
No choice depends on either lattice period. -/
theorem actualOldNativeOwnerChooseBlock432
    (δ cd bf P1 P2 P3 F0 squareThreshold:ℝ)
    (hδ:0<δ)(hcd:0<cd)(hbf:0<bf):
    ∃L0:ℝ,1≤L0∧∀L:ℝ,L0≤L→
      P1≤L^2*(Real.sqrt cd*δ)∧P2≤L^2*bf∧P3≤L^2*bf∧
      16*F0≤L*bf∧squareThreshold≤L^2:=by
  let L0:=max 1 (max (P1/(Real.sqrt cd*δ))
    (max (P2/bf) (max (P3/bf) (max (16*F0/bf) squareThreshold))))
  have h1:1≤L0:=le_max_left _ _
  refine ⟨L0,h1,fun L hL=>?_⟩
  have hL1:1≤L:=h1.trans hL
  have hs:L≤L^2:=by nlinarith only [mul_nonneg (show 0≤L by linarith) (sub_nonneg.mpr hL1)]
  have hP1:P1/(Real.sqrt cd*δ)≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hP2:P2/bf≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hP3:P3/bf≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have hF:16*F0/bf≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))))
  have hS:squareThreshold≤L:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))))
  have hd:0<Real.sqrt cd*δ:=mul_pos (Real.sqrt_pos.2 hcd) hδ
  exact ⟨((div_le_iff₀ hd).1 hP1).trans (mul_le_mul_of_nonneg_right hs hd.le),
    ((div_le_iff₀ hbf).1 hP2).trans (mul_le_mul_of_nonneg_right hs hbf.le),
    ((div_le_iff₀ hbf).1 hP3).trans (mul_le_mul_of_nonneg_right hs hbf.le),
    (div_le_iff₀ hbf).1 hF,hS.trans hs⟩

/-- After L is chosen, one W threshold pays the original pre-noise
and affected noise scalar costs with the same fixed κmin; N0 must
be taken from the actual stage upper cap, not from a later period. -/
theorem actualOldNativeOwnerChooseNoise432 (κmin Pnoise N0:ℝ)(hκ:0<κmin):
    ∃W0:ℝ,0<W0∧∀W:ℝ,W0≤W→
      Pnoise≤Real.sqrt κmin*W∧8*N0≤κmin*W:=by
  let W0:=max 1 (max (Pnoise/Real.sqrt κmin) (8*N0/κmin))
  have hw1:1≤W0:=le_max_left _ _
  refine ⟨W0,by linarith,fun W hw=>?_⟩
  have hp:Pnoise/Real.sqrt κmin≤W:=(le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have hn:8*N0/κmin≤W:=(le_max_right _ _).trans ((le_max_right _ _).trans hw)
  exact ⟨by simpa only [mul_comm W] using (div_le_iff₀ (Real.sqrt_pos.2 hκ)).1 hp,
    by simpa only [mul_comm W] using (div_le_iff₀ hκ).1 hn⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerChooseBlock432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerChooseNoise432
