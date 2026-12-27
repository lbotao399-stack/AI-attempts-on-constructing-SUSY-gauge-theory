import XuGap.GraphDense

/-!
# Bounded resolvents from the common core and their adjoints
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {t u : ℝ}
    {R U : H →L[ℂ] H}

structure CoreInverse (S : Module.End ℂ D) (t : ℝ) (R : H →L[ℂ] H) : Prop where
  pos : 0 < t
  dense : DenseRange fun x : D => (corePencil S t x : H)
  inverse : ∀ x : D, R (corePencil S t x) = x

theorem CoreInverse.le (r : CoreInverse S t R) (s : CoreSkew S) (x : H) :
    t * ‖R x‖ ≤ ‖x‖ := by
  refine r.dense.induction_on (p := fun v => t * ‖R v‖ ≤ ‖v‖) x
    (isClosed_le (by fun_prop) (by fun_prop)) (fun y => ?_)
  dsimp only
  rw [r.inverse]
  exact s.lower t y

theorem CoreSkew.neg (s : CoreSkew S) : CoreSkew (-S) := by
  intro x y
  rw [LinearMap.neg_apply,LinearMap.neg_apply,inner_neg_left,inner_neg_right,s]

theorem EnergyRegular.neg (b : EnergyRegular N S) : EnergyRegular N (-S) := by
  intro j
  simpa only [map_neg,LinearMap.neg_apply,norm_neg] using b j

theorem CoreInverse.identity (r : CoreInverse S t R) (p : CoreInverse S u U) (x : H) :
    U x = R x + ((t-u : ℝ) : ℂ) • R (U x) := by
  refine p.dense.induction_on (p := fun v => U v = R v + ((t-u : ℝ) : ℂ) • R (U v))
    x (isClosed_eq (by fun_prop) (by fun_prop)) (fun y => ?_)
  dsimp only
  rw [p.inverse,← map_smul,← map_add]
  have h : (corePencil S u y : H) + ((t-u : ℝ) : ℂ) • (y : H) = corePencil S t y := by
    simp only [corePencil,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
      Submodule.coe_add,Submodule.coe_smul,Complex.ofReal_sub]
    module
  rw [h,r.inverse]

variable [CompleteSpace H]

theorem CoreInverse.adjoint (r : CoreInverse S t R) (s : CoreSkew S)
    (h : DenseRange fun x : D => (corePencil (-S) t x : H)) :
    CoreInverse (-S) t (ContinuousLinearMap.adjoint R) := by
  refine ⟨r.pos,h,fun x => ?_⟩
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine r.dense.induction_on (p := fun v =>
    ⟪R v,(corePencil (-S) t x : H)⟫_ℂ = ⟪v,(x : H)⟫_ℂ) y
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun z => ?_)
  dsimp only
  rw [r.inverse]
  change ⟪z,corePencil (-S) t x⟫_ℂ = ⟪corePencil S t z,x⟫_ℂ
  simp only [corePencil,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,
    Module.End.one_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    inner_neg_right,Complex.conj_ofReal,s z x]

theorem CoreSkew.inverse (s : CoreSkew S) (ht : 0 < t)
    (h : DenseRange fun x : D => (corePencil S t x : H)) :
    ∃ R : H →L[ℂ] H, CoreInverse S t R := by
  let f := D.subtype.comp (corePencil S t)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have e : corePencil S t x = 0 := Subtype.ext hx
    have g := s.lower t x
    rw [e,norm_zero] at g
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right g ht)
  let w := LinearEquiv.ofInjective f inj
  let F := D.subtype.comp w.symm.toLinearMap
  have cost : ∀ y, ‖F y‖ ≤ (1/t) * ‖y‖ := by
    intro y
    obtain ⟨x,rfl⟩ := w.surjective y
    change ‖(w.symm (w x) : H)‖ ≤ _
    rw [w.symm_apply_apply,Submodule.norm_coe,one_div,← div_eq_inv_mul,le_div_iff₀ ht,mul_comm]
    exact s.lower t x
  let G := F.mkContinuous (1/t) cost
  have d : DenseRange (LinearMap.range f).subtypeL :=
    (show Dense (LinearMap.range f : Set H) from h).denseRange_val
  have e : IsUniformInducing (LinearMap.range f).subtypeL := isometry_subtype_coe.isUniformInducing
  refine ⟨G.extend _ d e,ht,h,fun x => ?_⟩
  change G.extend _ d e ((LinearMap.range f).subtypeL (w x)) = _
  rw [G.extend_eq _ d e]
  exact congrArg Subtype.val (w.symm_apply_apply x)

#print axioms XuGap.CoreInverse.le
#print axioms XuGap.CoreSkew.neg
#print axioms XuGap.EnergyRegular.neg
#print axioms XuGap.CoreInverse.identity
#print axioms XuGap.CoreInverse.adjoint
#print axioms XuGap.CoreSkew.inverse

end XuGap
