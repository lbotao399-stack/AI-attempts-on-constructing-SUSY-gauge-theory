import LocalBounds.RayDerivative

/-!
# Whole-word energy cuts and translation invariance of dotted charges

All reductions use the adjoints on the common domain. The commutation
with the bounded translation factors is proved by differentiating the
orbit. There is no claim about a choice of self-adjoint extension.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

def Compose.cutWord (s : Sector D) (he : 0 ≤ e) : Ops D →ₗ[ℂ] Op H where
  toFun := s.compress he
  map_add' := map_add _
  map_smul' := by
    intro c A
    ext v
    change s.P e (c • (A.act (s.cut.core he v) : H)) = c • s.P e (A.act (s.cut.core he v) : H)
    rw [map_smul]

theorem Compose.bar_reduce (q : Charges g φ) (he : 0 ≤ e) (j : Fin 2) (v : D) :
    s.P e ((q.Q j).dagger.act v : H) = q.physical.cutBar q.cut he j v := by
  apply ext_inner_left ℂ
  intro u
  rw [← s.cut.hermitian e he,← q.physical.cut_adjoint q.cut he j,
    ContinuousLinearMap.adjoint_inner_right]
  exact ((q.Q j).pair (s.cut.core he u) v).symm

theorem Compose.bar_bracket (q : Charges g φ) (he : 0 ≤ e) (j : Fin 2) (X : Ops D) :
    cutWord s he ((q.Q j).dagger * X - X * (q.Q j).dagger) =
      q.physical.cutBar q.cut he j * cutWord s he X -
      cutWord s he X * q.physical.cutBar q.cut he j := by
  have fix (v : H) : s.cut.core he (q.physical.cutBar q.cut he j v) =
      (q.Q j).dagger.act (s.cut.core he v) :=
    Subtype.ext (q.physical.preserve q.cut he (q.cut.core_fixed he v) j).2
  rw [map_sub (cutWord s he) ((q.Q j).dagger * X) (X * (q.Q j).dagger)]
  ext v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  congr 1
  · let y := X.act (s.cut.core he v)
    change s.P e ((q.Q j).dagger.act y : H) = q.physical.cutBar q.cut he j (s.P e y)
    rw [bar_reduce q he]
    exact congrArg (fun x => ((q.Q j).dagger.act x : H))
      (show s.cut.core he y = s.cut.core he (s.P e y) from Subtype.ext (s.cut.idem e he y).symm)
  · change s.P e (X.act ((q.Q j).dagger.act (s.cut.core he v)) : H) =
      s.P e (X.act (s.cut.core he (q.physical.cutBar q.cut he j v)) : H)
    rw [fix]

theorem Compose.bar_momentum (q : Charges g φ) (he : 0 ≤ e) (i : Fin 4) (j : Fin 2) :
    Commute (s.right he (g.π i)) (q.physical.cutBar q.cut he j) := by
  have fix (v : H) : s.cut.core he (q.physical.cutBar q.cut he j v) =
      (q.Q j).dagger.act (s.cut.core he v) :=
    Subtype.ext (q.physical.preserve q.cut he (q.cut.core_fixed he v) j).2
  have mom (v : H) : s.cut.core he (s.right he (g.π i) v) =
      (g.π i).act (s.cut.core he v) :=
    Subtype.ext (generator_band g he i (s.cut.core he v) (s.cut.core_fixed he v)).1
  apply ContinuousLinearMap.ext
  intro v
  change ((g.π i).act (s.cut.core he (q.physical.cutBar q.cut he j v)) : H) =
    ((q.Q j).dagger.act (s.cut.core he (s.right he (g.π i) v)) : H)
  rw [fix,mom]
  exact congrArg Subtype.val (DFunLike.congr_fun (q.physical.commBar i j).eq (s.cut.core he v))

theorem Compose.orbit_constant (g : Generators m) (he : 0 < e)
    (X : Op H) (hX : ∀ i, Commute (s.right he.le (g.π i)) X) (x : Spacetime) :
    (m.tr e).orbit X x = X := by
  have hd := (m.tr e).differentiable X
  have h (y : Spacetime) : fderiv ℝ ((m.tr e).orbit X) y = 0 := by
    have hz (i : Fin 4) : fderiv ℝ ((m.tr e).orbit X) y (Hook.e i) = 0 := by
      have a := g.direction i (fun _ => X) he y
      rw [g.partial_apply,Continuum.Generators.omega,dif_pos he,(hX i).eq,
        sub_self,smul_zero] at a
      simpa only [Translations.orbit,mul_zero,zero_mul] using
        ((hd y).hasFDerivAt.hasLineDerivAt (Hook.e i)).unique a
    apply ContinuousLinearMap.ext
    intro v
    rw [← spacetime_sum v,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,hz,smul_zero]
  exact (is_const_of_fderiv_eq_zero hd h x 0).trans ((m.tr e).origin X)

theorem Compose.bar_motion (q : Charges g φ) (he : 0 < e) (j : Fin 2)
    (x : Spacetime) : Commute ((m.tr e).L x) (q.physical.cutBar q.cut he.le j) ∧
      Commute ((m.tr e).R x) (q.physical.cutBar q.cut he.le j) := by
  have rev (y : Spacetime) : (m.tr e).L (-y) = (m.tr e).R y := by
    ext v
    rw [(cut_extensions g he (-y) v).1,(cut_extensions g he y v).2,neg_neg]
  have h (y : Spacetime) : Commute ((m.tr e).L y) (q.physical.cutBar q.cut he.le j) := by
    have a := orbit_constant g he _ (fun i => bar_momentum q he.le i j) y
    have b := congrArg (fun A => A * (m.tr e).L y) a
    simp only [Translations.orbit,← rev,mul_assoc,← (m.tr e).mulL,neg_add_cancel,
      (m.tr e).l0,mul_one] at b
    exact b
  exact ⟨h x,by rw [← rev]; exact h _⟩

theorem Compose.momentum_motion (g : Generators m) (he : 0 < e) (i : Fin 4)
    (x : Spacetime) : Commute ((m.tr e).L x) (s.right he.le (g.π i)) ∧
      Commute ((m.tr e).R x) (s.right he.le (g.π i)) := by
  have h (y : Spacetime) : Commute ((m.tr e).L y) (s.right he.le (g.π i)) := by
    have a := g.left _ he i
    unfold HasLineDerivAt at a
    have l := a.const_mul ((m.tr e).L y)
    have r := a.mul_const ((m.tr e).L y)
    have eq := l.unique (by simpa only [← (m.tr e).mulL,add_comm y] using r :
      HasDerivAt (fun t : ℝ => (m.tr e).L y * (m.tr e).L (0 + t • Continuum.basis i))
        ((Complex.I • s.right he.le (g.π i)) * (m.tr e).L y) 0)
    rw [mul_smul_comm,smul_mul_assoc] at eq
    exact smul_right_injective _ Complex.I_ne_zero eq
  have r : (m.tr e).R x = (m.tr e).L (-x) := by
    ext v
    rw [(cut_extensions g he (-x) v).1,(cut_extensions g he x v).2,neg_neg]
  exact ⟨h x,by rw [r]; exact h _⟩

#print axioms XuGap.Compose.bar_reduce
#print axioms XuGap.Compose.bar_bracket
#print axioms XuGap.Compose.bar_momentum
#print axioms XuGap.Compose.orbit_constant
#print axioms XuGap.Compose.bar_motion
#print axioms XuGap.Compose.momentum_motion
end XuGap
