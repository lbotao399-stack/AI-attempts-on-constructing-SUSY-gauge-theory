import XuGap.DottedContent

/-!
# Recovering every weight from covariance on pure dotted powers
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)

theorem SpinKinematics.inverse_forward (B : SpinKinematics Z.action) (t : ℝ) :
    B.matrix (B.forward t)⁻¹ = longSpin (Real.exp (t/2) : ℂ)⁻¹ := by
  apply LinearMap.ext
  intro u
  have e := longSpin_cancel (Complex.ofReal_ne_zero.mpr (Real.exp_pos (t/2)).ne') u
  rw [← B.forward_symbol t] at e
  calc
    _ = B.matrix (B.forward t)⁻¹ (B.matrix (B.forward t)
        (longSpin (Real.exp (t/2) : ℂ)⁻¹ u)) := congrArg _ e.symm
    _ = _ := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

theorem PureDotted.diagonal {G : SpinSlots 1 (n+1) →ₗ[ℂ] V} (k : PureDotted R G)
    (t : ℝ) (x : SpinSlots 1 (n+1)) :
    R.pull t (G x) = G (dottedStretch n (Real.exp (t/2)) x) := by
  let L := (R.pull t).comp G - G.comp (dottedStretch n (Real.exp (t/2)))
  have a : Submodule.span ℂ (extremal 1 (n+1) '' univ) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,_,rfl⟩
    rw [← dottedMonomial_line]
    apply LinearMap.mem_ker.mpr
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,PointLorentz.pull,k _ _,
      B.inverse_forward,longSpin_dotted (by rw [map_inv₀,Complex.conj_ofReal] : conj ((Real.exp (t/2):ℂ)⁻¹) =
        (Real.exp (t/2):ℂ)⁻¹),dottedStretch_power,sub_self]
  rw [extremal_span 1 (n+1) isOpen_univ univ_nonempty] at a
  exact sub_eq_zero.mp (show L x = 0 from a Submodule.mem_top)

theorem dotted_power_scale (n : ℕ) (i : Fin (n+1)) (t : ℝ) :
    (Real.exp (t/2):ℂ)^(n-i.val) * ((Real.exp (t/2):ℂ)⁻¹)^i.val =
      (Real.exp (t*((n:ℝ)/2 - i.val)):ℂ) := by
  have h : i.val ≤ n := by omega
  rw [← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Nat.cast_sub h]
  congr 2
  ring

#print axioms XuGap.SpinKinematics.inverse_forward
#print axioms XuGap.PureDotted.diagonal
#print axioms XuGap.dotted_power_scale

end XuGap
