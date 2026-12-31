import TargetReconstruction.FluxInputs.LatticeBase
import TargetReconstruction.FluxInputs.LatticeOne
import TargetReconstruction.WardInputs.OperatorWords
import TargetReconstruction.Identities.Words

namespace TargetReconstruction.Flux
open Complex MeasureTheory Paper SectorIdentity Ward.Operator
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

namespace Algebra
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

/-- A product profile takes real values. -/
theorem real_profile {τ r : ℝ} {h : Test} (p : IsProfile τ r h) (x : Space) :
    h x = conj (h x) := by
  obtain ⟨t,b,_,_,_,_,e⟩ := p
  rw [e,map_mul,conj_ofReal,conj_ofReal]

/-- The conjugate test has support inside the same ball. -/
theorem conj_bound {ρ : ℝ} {f : Test} (h : ∀ x ∈ tsupport f, ‖x‖ ≤ ρ) :
    ∀ x ∈ tsupport (conjugateTest f), ‖x‖ ≤ ρ := by
  intro x hx
  refine h x (closure_mono (s := Function.support (conjugateTest f)) ?_ hx)
  intro y hy e
  apply hy
  change conj (f y) = 0
  rw [e,map_zero]

/-- A compactly supported test admits a profile with a sufficiently large plateau. -/
theorem profile_for (f : Test) (hf : HasCompactSupport f) :
    ∃ τ ρ r : ℝ, ∃ h : Test, 0 ≤ τ ∧ 0 ≤ ρ ∧ τ + 2*ρ < r ∧
      IsProfile τ r h ∧ ∀ x ∈ tsupport f, ‖x‖ ≤ ρ := by
  obtain ⟨t,dt,st,it⟩ := Lattice.time_exists
  obtain ⟨τ,hτ,bt⟩ := Lattice.radius st
  obtain ⟨ρ,hρ,bf⟩ := Lattice.radius hf
  let r := τ + 2*ρ + 1
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨r,r+1,hr,by linarith⟩
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  obtain ⟨h,_,hh⟩ := Lattice.profile dt st (b.contDiff.comp e.contDiff)
    (b.hasCompactSupport.comp_homeomorph e.toHomeomorph)
  refine ⟨τ,ρ,r,h,hτ,hρ,by unfold r; linarith,⟨t,b ∘ e,?_,it,?_,
    b.hasCompactSupport.comp_homeomorph e.toHomeomorph,fun x => (hh x).trans (ofReal_mul _ _)⟩,bf⟩
  · intro x hx
    by_contra hn
    exact hx.not_ge (by simpa using bt x (subset_tsupport _ hn))
  · intro y hy
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨hr.le, ?_⟩
    change ∑ i, ‖y i‖ ^ 2 ≤ r ^ 2
    simpa only [Real.norm_eq_abs, sq_abs] using hy

/-- Taking two adjoints leaves the field unchanged. -/
theorem twice (W : Wightman o T) (v : V) (f : Test) :
    T.field (o.star (o.star v)) f = T.field v f := by
  apply LinearMap.ext
  intro ψ
  apply ext_inner_left ℂ
  intro χ
  exact (W.adjoint (o.star v) (conjugateTest f) f χ ψ
    (fun x => (starRingEnd_self_apply (f x)).symm)).symm.trans
    (TargetReconstruction.Algebra.adj W v f (conjugateTest f) (fun _ => rfl) χ ψ)

/-- Parity preserves the field equality obtained by taking two adjoints. -/
theorem par_twice_field (W : Wightman o T) (v : V) (f : Test) :
    T.field (o.par (o.star (o.star v))) f = T.field (o.par v) f := by
  apply LinearMap.ext
  intro ψ
  apply ext_inner_left ℂ
  intro χ
  have e (a : V) : T.field (o.par (o.star (o.par a))) f = T.field (o.star a) f := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have hf : ∀ z, f z = conj (conjugateTest f z) :=
      fun z => (starRingEnd_self_apply (f z)).symm
    exact (par_adj W a _ _ hf y x).symm.trans (W.adjoint _ _ _ _ _ hf)
  have a := e (o.par (o.star v))
  rw [TargetReconstruction.Algebra.par_twice] at a
  rw [a]
  have p : T.field (o.par (o.star v)) (conjugateTest f) =
      T.field (o.star (o.par v)) (conjugateTest f) := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have b := par_adj W (o.par v) f (conjugateTest f) (fun _ => rfl) y x
    rw [TargetReconstruction.Algebra.par_twice] at b
    exact b.symm.trans (W.adjoint _ _ _ _ _ (fun _ => rfl))
  have hf : ∀ z, f z = conj (conjugateTest f z) :=
    fun z => (starRingEnd_self_apply (f z)).symm
  have b := W.adjoint (o.par (o.star v)) _ _ χ ψ hf
  rw [p] at b
  exact b.symm.trans (TargetReconstruction.Algebra.adj W (o.par v) f _ (fun _ => rfl) χ ψ)

end Algebra

/-- The adjoint current implements the adjoint variation on the common domain. -/
theorem adjointCommuteNode : AdjointCommuteNode := by
  intro V _ _ o T W J D hd τ ρ r h f ht hp hr pf sf v ψ
  let g := conjugateTest f
  have hg : ∀ x, g x = conj (f x) := fun _ => rfl
  have ah (x y : T.domain) : ⟪T.field (o.star J) h x,y⟫_ℂ = ⟪x,T.field J h y⟫_ℂ :=
    TargetReconstruction.Algebra.adj W J h h (Algebra.real_profile pf) x y
  have af (x y : T.domain) : ⟪T.field (o.par v) f x,y⟫_ℂ =
      ⟪x,T.field (o.star (o.par v)) g y⟫_ℂ := W.adjoint _ _ _ _ _ hg
  apply ext_inner_right ℂ
  intro χ
  rw [inner_sub_left, ah, par_adj W v f g hg, af, ah, adjoint_letter W D v f g hg,
    ← hd τ ρ r h g ht hp hr pf (Algebra.conj_bound sf), inner_sub_right, neg_sub]

/-- Taking the adjoint conjugates the vacuum expectation of the current variation. -/
theorem adjointNumberNode : AdjointNumberNode := by
  intro V _ _ o T W J D hj hd
  let Ω : T.domain := ⟨T.vacuum,W.vacuum_mem⟩
  obtain ⟨f,hf,fi⟩ := Scaling.exists_unit
  obtain ⟨τ,ρ,r,h,ht,hp,hr,pf,sf⟩ := Algebra.profile_for f hf
  have a := adjointCommuteNode V o T W J D hd τ ρ r h f ht hp hr pf sf
  have e := a (o.star (o.star J)) Ω
  rw [Algebra.twice W,Algebra.par_twice_field W, a] at e
  have gi : ∫ x, conjugateTest f x = 1 := by
    change ∫ x, conj (f x) = 1
    rw [integral_conj,fi,map_one]
  have d := adjoint_letter W D J f (conjugateTest f) (fun _ => rfl) Ω Ω
  have hn : T.field (-D (o.star J)) (conjugateTest f) Ω =
      -T.field (D (o.star J)) (conjugateTest f) Ω :=
    map_neg (W.labelMap _ Ω) _
  rw [hj,map_neg,map_neg,hn,inner_neg_right,neg_neg] at d
  rw [← Lattice.one_point W (Ω := Ω) rfl _ f fi, ← e,
    ← Lattice.one_point W (Ω := Ω) rfl _ _ gi]
  exact (inner_conj_symm (𝕜 := ℂ) _ _).symm.trans (congrArg (conj : ℂ → ℂ) d)

end
end TargetReconstruction.Flux
