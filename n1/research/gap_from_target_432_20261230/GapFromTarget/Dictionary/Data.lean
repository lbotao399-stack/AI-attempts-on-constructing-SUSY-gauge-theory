import GapFromTarget.Dictionary.Rep
import TargetReconstruction.Statements.ChargeExtension
import GoT.Proof.RealFormDense

/-!
# One sector as a `GoT.Theory`

`Sector` collects what is known about one sector `F`. `theory` is this sector in the frame of the gap theorem; its labels are the labels of `F`
modulo those whose field is zero in `F`. The two operators `Q`, `Qstar` are those of `ChargeExtension`.
-/

noncomputable section
open Complex MeasureTheory Filter Matrix
open Paper (Space Field)
open TargetReconstruction (Ops Wightman Regular ChargeLaws unit)
open LatticeDag.Action (sg)
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- One sector with its charges on all smooth vectors. -/
structure Sector (o : Ops V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (F : TargetReconstruction.Theory V) where
  wightman : Wightman o F
  regular : Regular F
  unique : F.Unique
  derivative : ∀ μ v (f f' : TargetReconstruction.Test), (∀ x, f' x = fderiv ℝ f x (EuclideanSpace.single μ 1)) → ∀ ψ : F.domain,
    F.field (d μ v) f ψ = (if μ = 3 then I else -1 : ℂ) • F.field v f' ψ
  Q : Fin 2 → F.domain →ₗ[ℂ] F.domain
  Qstar : Fin 2 → F.domain →ₗ[ℂ] F.domain
  charges : ChargeLaws o F δ δstar Q Qstar
  vacuum : ∀ α (Ω : F.domain), (Ω : F.H) = F.vacuum → Q α Ω = 0 ∧ Qstar α Ω = 0

variable {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}

/-- A test function in the coordinates of the target. -/
def pull : GoT.Test →L[ℂ] TargetReconstruction.Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pt.symm.toContinuousLinearEquiv

theorem pull_apply (h : GoT.Test) (x : GoT.E4) : pull h (point x) = h x := by
  change h (pt.symm (pt x)) = h x
  rw [pt.symm_apply_apply]

namespace Sector
variable (S : Sector o d δ δstar F)
include S

/-- The labels whose field is zero in this sector. -/
def null : Submodule ℂ V where
  carrier := {v | ∀ f, F.field v f = 0}
  zero_mem' f := LinearMap.ext fun ψ => by simpa using S.wightman.linear_label 1 0 0 f ψ
  add_mem' {v w} hv hw f := LinearMap.ext fun ψ => by simpa [hv f, hw f] using S.wightman.linear_label 1 v w f ψ
  smul_mem' c v hv f := LinearMap.ext fun ψ => by
    have z : F.field 0 f ψ = 0 := by simpa using S.wightman.linear_label 1 0 0 f ψ
    simpa [hv f, z] using S.wightman.linear_label c v 0 f ψ

theorem mem_null {v : V} : v ∈ S.null ↔ ∀ f, F.field v f = 0 := Iff.rfl

/-- The field as a linear map of the label and of the test function. -/
def smeared : V →ₗ[ℂ] TargetReconstruction.Test →ₗ[ℂ] Module.End ℂ F.domain where
  toFun v :=
    { toFun f := F.field v f
      map_add' f g := LinearMap.ext fun ψ => by simpa using S.wightman.linear v 1 f g ψ
      map_smul' c f := LinearMap.ext fun ψ => by
        have z : F.field v 0 ψ = 0 := by simpa using S.wightman.linear v 1 0 0 ψ
        simpa [z] using S.wightman.linear v c f 0 ψ }
  map_add' v w := LinearMap.ext fun f => LinearMap.ext fun ψ => by simpa using S.wightman.linear_label 1 v w f ψ
  map_smul' c v := LinearMap.ext fun f => LinearMap.ext fun ψ => by
    have z : F.field 0 f ψ = 0 := by simpa using S.wightman.linear_label 1 0 0 f ψ
    simpa [z] using S.wightman.linear_label c v 0 f ψ

@[simp] theorem smeared_apply (v : V) (f : TargetReconstruction.Test) (ψ : F.domain) : S.smeared v f ψ = F.field v f ψ := rfl

/-- `F.domain` and the smooth vectors of `rep`. -/
abbrev e : F.domain ≃ₗ[ℂ] (rep S.wightman).smooth := dom S.wightman S.regular

theorem null_star : S.null ≤ S.null.comap o.star := by
  intro v hv f
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  let g := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f
  have hg (x : Space) : f x = conj (g x) := (conj_conj (f x)).symm
  have h := S.wightman.adjoint v g f (F.field (o.star v) f ψ) ψ hg
  rw [hv g, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_left] at h
  exact inner_self_eq_zero.mp h.symm

private theorem null_rot_real (A B : GoT.SL2) (hAB : TargetReconstruction.IsConj A B)
    {v : V} (hv : v ∈ S.null) : o.rot (A, B) v ∈ S.null := by
  intro f
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  let L := (pt.symm.toContinuousLinearEquiv.trans (GoT.Lorentz.lorE A)).trans
    pt.toContinuousLinearEquiv
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L f
  have hg (x : Space) : f (0 + WithLp.toLp 2 (Paper.lorentz A *ᵥ x.ofLp)) = g x := by
    obtain ⟨y, rfl⟩ := pt.surjective x
    rw [zero_add, pt_apply, ← point_lorentz]
    change _ = f (pt (GoT.lorentz A (pt.symm (pt y))))
    rw [pt.symm_apply_apply]
    rfl
  let χ : F.domain := ⟨F.poincare 0 A⁻¹ ψ, S.wightman.poincare_domain 0 A⁻¹ ψ ψ.property⟩
  have hχ : F.poincare 0 A χ = ψ := by
    have h := S.wightman.poincare_mul 0 0 A A⁻¹
    simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, add_zero,
      mul_inv_cancel, S.wightman.poincare_one] at h
    exact congrArg (fun U => U (ψ : F.H)) h.symm
  have h := S.wightman.covariant 0 A B v g f χ ψ hAB hg hχ
  rw [hv g, LinearMap.zero_apply, Submodule.coe_zero, map_zero] at h
  exact h.symm

/-- By covariance for the pairs `(A, Ā)`. The action is polynomial, and these pairs are dense in the sense of Zariski (`GoT.Proof.RealFormDense`). -/
theorem null_rot (g : GoT.SL2 × GoT.SL2) : S.null ≤ S.null.comap (o.rot g) := by
  intro v hv f
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  let χ : F.H := F.field (o.rot g v) f ψ
  let r : V →ₗ[ℂ] ℂ := (innerSL ℂ χ).toLinearMap.comp
    (F.domain.subtype.comp ((S.smeared.flip f).flip ψ))
  obtain ⟨p, hp⟩ := o.polynomial v r
  have he (A B : GoT.SL2) : r (o.rot (A, B) v) = p.eval (GoT.entries A B) := hp A B
  have hz (A B : GoT.SL2) (hAB : B.val = A.val.map conj) : p.eval (GoT.entries A B) = 0 := by
    rw [← he]
    change ⟪χ, (F.field (o.rot (A, B) v) f ψ : F.H)⟫_ℂ = 0
    rw [S.null_rot_real A B hAB hv f, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_right]
  have h : r (o.rot g v) = 0 := (he g.1 g.2).trans (GoT.Proof.RealFormDense p hz g.1 g.2)
  exact inner_self_eq_zero.mp (show ⟪χ, χ⟫_ℂ = 0 from h)

theorem null_der (μ : Fin 4) : S.null ≤ S.null.comap (d μ) := by
  intro v hv f
  refine LinearMap.ext fun ψ => ?_
  rw [S.derivative μ v f (LineDeriv.lineDerivOp (EuclideanSpace.single μ (1 : ℝ) : Space) f) (fun x => rfl) ψ, hv]
  simp

theorem null_variation (α : Fin 2) : S.null ≤ S.null.comap (δ α) := by
  intro v hv f
  refine LinearMap.ext fun ψ => ?_
  have hpar : o.par v ∈ S.null := S.null_rot (-1, -1) hv
  rw [← S.charges.variation, hv f, hpar f]
  simp

theorem null_variation_star (α : Fin 2) : S.null ≤ S.null.comap (δstar α) := by
  intro v hv f
  refine LinearMap.ext fun ψ => ?_
  have hpar : o.par v ∈ S.null := S.null_rot (-1, -1) hv
  rw [← S.charges.variation_star, hv f, hpar f]
  simp

/-- The labels in this sector. -/
abbrev Label := V ⧸ S.null

/-- An operator on `F.domain` as one on the smooth vectors. -/
def move (A : Module.End ℂ F.domain) : Module.End ℂ (rep S.wightman).smooth := S.e.conj A

theorem move_apply (A : Module.End ℂ F.domain) (ψ : F.domain) : S.move A (S.e ψ) = S.e (A ψ) := by
  rw [move, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- The fields on smooth vectors, for labels in `V`. -/
def lift : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ (rep S.wightman).smooth where
  toFun v :=
    { toFun h := S.e.conj (S.smeared v (pull h))
      map_add' f g := by rw [map_add, map_add, map_add]
      map_smul' c f := by rw [map_smul, map_smul, map_smul, RingHom.id_apply] }
  map_add' v w := LinearMap.ext fun h => by
    change S.e.conj (S.smeared (v + w) (pull h)) = S.e.conj (S.smeared v (pull h)) + S.e.conj (S.smeared w (pull h))
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c v := LinearMap.ext fun h => by
    change S.e.conj (S.smeared (c • v) (pull h)) = c • S.e.conj (S.smeared v (pull h))
    rw [map_smul, LinearMap.smul_apply, map_smul]

theorem lift_null (v : V) (hv : v ∈ S.null) : S.lift v = 0 := LinearMap.ext fun h => by
  have z : S.smeared v (pull h) = 0 := hv (pull h)
  change S.e.conj (S.smeared v (pull h)) = 0
  rw [z, map_zero]

/-- The fields on smooth vectors, for labels modulo null labels. -/
def act : S.Label →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ (rep S.wightman).smooth where
  toFun := Quotient.lift (fun v => S.lift v) fun v w h => by
    have k : v - w ∈ S.null := (Submodule.quotientRel_def _).mp h
    have z := S.lift_null _ k
    rwa [map_sub, sub_eq_zero] at z
  map_add' := by
    rintro ⟨v⟩ ⟨w⟩
    exact S.lift.map_add v w
  map_smul' := by
    rintro c ⟨v⟩
    exact S.lift.map_smul c v

/-- The sector in the frame of the gap theorem. The number `rb` has no meaning here. -/
def theory (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V) : GoT.Theory where
  H := F.H
  U := rep S.wightman
  Ω := S.e ⟨F.vacuum, S.wightman.vacuum_mem⟩
  L := S.Label
  dim n := (N.dim n).map S.null.mkQ
  field := S.act
  der μ := -S.null.mapQ S.null (d (index μ)) (S.null_der _)
  star := S.null.mapQ S.null o.star S.null_star
  rot :=
    { toFun g := S.null.mapQ S.null (o.rot g) (S.null_rot g)
      map_one' := by ext v; simp
      map_mul' g h := by ext v; simp }
  δ α := S.null.mapQ S.null (δ α) (S.null_variation α)
  δb α := -S.null.mapQ S.null (δstar α) (S.null_variation_star α)
  Q α := S.move (S.Q α)
  Qb α := -S.move (S.Qstar α)
  a := 2
  r := N.r
  rb := 0
  φ := S.null.mkQ (j (unit (.bilinear true)))
  φb := S.null.mkQ (j (unit (.bilinear false)))
  R μ := S.null.mkQ (N.R μ)
  J μ α := S.null.mkQ (N.J μ α)
  Jb μ α := -(sg μ • S.null.mkQ (o.star (N.J μ α)))
  Θ μ ν := S.null.mkQ (N.Θ μ ν)

/-- The field of the new theory on a vector of the old one. -/
theorem field_apply (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V) (v : V) (h : GoT.Test) (ψ : F.domain) :
    (S.theory j N).field (S.null.mkQ v) h (S.e ψ) = S.e (F.field v (pull h) ψ) := by
  change S.act (Submodule.Quotient.mk v) h (S.e ψ) = _
  exact S.move_apply (S.smeared v (pull h)) ψ

/-- `theory` is the sector in the sense of `Frame`. -/
def frame (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V) : Frame o j d δ δstar N F (S.theory j N) where
  i := LinearIsometryEquiv.refl ℂ F.H
  q := S.null.mkQ
  surjective := S.null.mkQ_surjective
  kernel v := (Submodule.Quotient.mk_eq_zero _).trans S.mem_null
  vacuum := rfl
  trans _ _ := rfl
  lor _ _ := rfl
  field v f h hf ψ χ hχ := by
    have e1 : pull h = f := by
      ext x
      obtain ⟨y, rfl⟩ := pt.surjective x
      exact (pull_apply h y).trans (hf y)
    have e2 : χ = S.e ψ := Subtype.ext hχ
    subst e2
    rw [← e1]
    exact congrArg (fun χ : (rep S.wightman).smooth => (χ : F.H)) (S.field_apply j N v h ψ)
  dim _ := rfl
  star _ := rfl
  rot _ _ := rfl
  der _ _ := rfl
  variation _ _ := rfl
  variation_star _ _ := rfl
  a := rfl
  r := rfl
  φ := rfl
  φb := rfl
  R _ := rfl
  J _ _ := rfl
  Jb _ _ := rfl
  Θ _ _ := rfl

end Sector
end GapFromTarget.Dictionary
