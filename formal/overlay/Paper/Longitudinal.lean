import Paper.TwoGridWave

/-! # Longitudinal waves at the actual mesh frequency

Both real phases are exact periodic gauge transformations even before
taking a derivative. The identity holds for the full gauged vacuum. -/

namespace Paper.Wave
noncomputable section
variable {N : ℕ+}

lemma shift_sin (q : ℝ) (h : q*N.val=2*Real.pi) (θ : ℝ) (x : ZMod N.val) :
    Real.sin (q*(x+1).val+θ) = Real.sin (q*x.val+θ+q) := by
  have t : (x+1).val=(x.val+1)%N.val := by
    rw [← ZMod.val_natCast]
    simp
  rw [t]
  have u := x.val_lt
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt u) with a|a
  · rw [Nat.mod_eq_of_lt a]
    push_cast
    congr 1
    ring
  rw [show x.val+1=N.val from a,Nat.mod_self,Nat.cast_zero,mul_zero,zero_add]
  have b : q*x.val+θ+q=θ+2*Real.pi := by
    have c : (N.val:ℝ)=(x.val:ℝ)+1 := by exact_mod_cast a.symm
    rw [← h,c]
    ring
  rw [b,Real.sin_add_two_pi]

theorem longitudinal (q : ℝ) (h : q*N.val=2*Real.pi) (k : Real.sin (q/2) ≠ 0)
    (θ t : ℝ) : ∃ u, wave N 1 q θ t = gaugeTransform u (trivialField N) := by
  let f := fun x : Lattice N => -t/(2*Real.sin (q/2)) * Real.sin (q*(x 1).val+(θ-q/2))
  have l (x : Lattice N) : f x - f (x+unitStep 1)= t*Real.cos (q*(x 1).val+θ) := by
    unfold f
    rw [Pi.add_apply,step_self,shift_sin q h,← mul_sub,Real.sin_sub_sin]
    rw [show (q*↑(x 1).val+(θ-q/2)-(q*↑(x 1).val+(θ-q/2)+q))/2= -(q/2) by ring,
      Real.sin_neg,
      show (q*↑(x 1).val+(θ-q/2)+(q*↑(x 1).val+(θ-q/2)+q))/2=q*↑(x 1).val+θ by ring]
    field_simp
  refine ⟨fun x => arc 2 (f x),?_⟩
  funext ⟨x,i⟩
  simp only [gaugeTransform,trivialField,mul_one,wave]
  rw [eq_mul_inv_iff_mul_eq]
  split
  · rename_i e
    subst i
    rw [← arc_add,← l,sub_add_cancel]
  · rename_i e
    rw [one_mul]
    unfold f
    rw [Pi.add_apply,step_other e,add_zero]

theorem vacuum (cut : Lattice N) (q : ℝ) (h : q*(N*2 : ℕ+).val=2*Real.pi)
    (k : Real.sin (q/2) ≠ 0) (θ t m : ℝ) :
    gluinoIntegral cut (fermionLinks (wave (N*2) 1 q θ t)) m 0 =
      gluinoIntegral cut (trivialField N) m 0 := by
  obtain ⟨u,e⟩ := longitudinal q h k θ t
  rw [e,links_gauge,links_trivial,gluino_gauge cut _ _ trivial_regular,Matrix.mul_zero,Matrix.zero_mul]

end
end Paper.Wave
