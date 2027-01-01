import GapAverage.Frames.Basic
import GapFromTarget.Dictionary.Data

/-!
# A frame for a theory with zero fields preserved by the variations
-/

noncomputable section
open Complex Matrix
open Paper (Space Field)
open TargetReconstruction (Ops Wightman Regular unit)
open GapFromTarget GapFromTarget.Dictionary
open LatticeDag.Action (sg)
open scoped InnerProductSpace SchwartzMap ComplexConjugate

namespace GapAverage.Frames

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {F : TargetReconstruction.Theory V} (hF : Wightman o F)

-- Adapted from GapFromTarget.Dictionary.Sector in Dictionary/Data.lean.
-- The null labels, smeared fields and proofs for star and rotations only use the Wightman laws.
private def null : Submodule ℂ V where
  carrier := {v | ∀ f, F.field v f = 0}
  zero_mem' f := LinearMap.ext fun ψ => by simpa using hF.linear_label 1 0 0 f ψ
  add_mem' {v w} hv hw f := LinearMap.ext fun ψ => by simpa [hv f, hw f] using hF.linear_label 1 v w f ψ
  smul_mem' c v hv f := LinearMap.ext fun ψ => by
    have z : F.field 0 f ψ = 0 := by simpa using hF.linear_label 1 0 0 f ψ
    simpa [hv f, z] using hF.linear_label c v 0 f ψ

/-- The field as a linear map of the label and of the test function. -/
private def smeared : V →ₗ[ℂ] TargetReconstruction.Test →ₗ[ℂ] Module.End ℂ F.domain where
  toFun v :=
    { toFun f := F.field v f
      map_add' f g := LinearMap.ext fun ψ => by simpa using hF.linear v 1 f g ψ
      map_smul' c f := LinearMap.ext fun ψ => by
        have z : F.field v 0 ψ = 0 := by simpa using hF.linear v 1 0 0 ψ
        simpa [z] using hF.linear v c f 0 ψ }
  map_add' v w := LinearMap.ext fun f => LinearMap.ext fun ψ => by simpa using hF.linear_label 1 v w f ψ
  map_smul' c v := LinearMap.ext fun f => LinearMap.ext fun ψ => by
    have z : F.field 0 f ψ = 0 := by simpa using hF.linear_label 1 0 0 f ψ
    simpa [z] using hF.linear_label c v 0 f ψ

private theorem null_star : null hF ≤ (null hF).comap o.star := by
  intro v hv f
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  let g := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f
  have hg (x : Space) : f x = conj (g x) := (conj_conj (f x)).symm
  have h := hF.adjoint v g f (F.field (o.star v) f ψ) ψ hg
  rw [hv g, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_left] at h
  exact inner_self_eq_zero.mp h.symm

private theorem null_rot_real (A B : GoT.SL2) (hAB : TargetReconstruction.IsConj A B)
    {v : V} (hv : v ∈ null hF) : o.rot (A, B) v ∈ null hF := by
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
  let χ : F.domain := ⟨F.poincare 0 A⁻¹ ψ, hF.poincare_domain 0 A⁻¹ ψ ψ.property⟩
  have hχ : F.poincare 0 A χ = ψ := by
    have h := hF.poincare_mul 0 0 A A⁻¹
    simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, add_zero,
      mul_inv_cancel, hF.poincare_one] at h
    exact congrArg (fun U => U (ψ : F.H)) h.symm
  have h := hF.covariant 0 A B v g f χ ψ hAB hg hχ
  rw [hv g, LinearMap.zero_apply, Submodule.coe_zero, map_zero] at h
  exact h.symm

/-- By covariance for the pairs `(A, Ā)`. The action is polynomial, and these pairs are dense in the sense of Zariski (`GoT.Proof.RealFormDense`). -/
private theorem null_rot (g : GoT.SL2 × GoT.SL2) : null hF ≤ (null hF).comap (o.rot g) := by
  intro v hv f
  refine LinearMap.ext fun ψ => Subtype.ext ?_
  let χ : F.H := F.field (o.rot g v) f ψ
  let r : V →ₗ[ℂ] ℂ := (innerSL ℂ χ).toLinearMap.comp
    (F.domain.subtype.comp (((smeared hF).flip f).flip ψ))
  obtain ⟨p, hp⟩ := o.polynomial v r
  have he (A B : GoT.SL2) : r (o.rot (A, B) v) = p.eval (GoT.entries A B) := hp A B
  have hz (A B : GoT.SL2) (hAB : B.val = A.val.map conj) : p.eval (GoT.entries A B) = 0 := by
    rw [← he]
    change ⟪χ, (F.field (o.rot (A, B) v) f ψ : F.H)⟫_ℂ = 0
    rw [null_rot_real hF A B hAB hv f, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_right]
  have h : r (o.rot g v) = 0 := (he g.1 g.2).trans (GoT.Proof.RealFormDense p hz g.1 g.2)
  exact inner_self_eq_zero.mp (show ⟪χ, χ⟫_ℂ = 0 from h)

/-- The fields on smooth vectors, for labels in `V`. -/
private def liftField (hr : Regular F) : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ (rep hF).smooth where
  toFun v :=
    { toFun h := (dom hF hr).conj (smeared hF v (pull h))
      map_add' f g := by rw [map_add, map_add, map_add]
      map_smul' c f := by rw [map_smul, map_smul, map_smul, RingHom.id_apply] }
  map_add' v w := LinearMap.ext fun h => by
    change (dom hF hr).conj (smeared hF (v + w) (pull h)) = (dom hF hr).conj (smeared hF v (pull h)) + (dom hF hr).conj (smeared hF w (pull h))
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c v := LinearMap.ext fun h => by
    change (dom hF hr).conj (smeared hF (c • v) (pull h)) = c • (dom hF hr).conj (smeared hF v (pull h))
    rw [map_smul, LinearMap.smul_apply, map_smul]

/-- The field on the quotient of the labels by zero fields. -/
private def act (hr : Regular F) : (V ⧸ null hF) →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ (rep hF).smooth where
  toFun := Quotient.lift (fun v => liftField hF hr v) fun v w h => by
    have k : v - w ∈ null hF := (Submodule.quotientRel_def _).mp h
    have z : liftField hF hr (v - w) = 0 := LinearMap.ext fun f => by
      change (dom hF hr).conj (F.field (v - w) (pull f)) = 0
      rw [k (pull f), map_zero]
    rwa [map_sub, sub_eq_zero] at z
  map_add' := by
    rintro ⟨v⟩ ⟨w⟩
    exact (liftField hF hr).map_add v w
  map_smul' := by
    rintro c ⟨v⟩
    exact (liftField hF hr).map_smul c v

private def theory (hr : Regular F) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (hd : ∀ μ v, Zero F v → Zero F (d μ v)) (hδ : ∀ α v, Zero F v → Zero F (δ α v)) (hδstar : ∀ α v, Zero F v → Zero F (δstar α v)) : GoT.Theory :=
  let M := null hF
  {
    H := F.H
    U := rep hF
    Ω := dom hF hr ⟨F.vacuum, hF.vacuum_mem⟩
    L := V ⧸ M
    dim n := (N.dim n).map M.mkQ
    field := act hF hr
    der μ := -M.mapQ M (d (index μ)) (fun {v} => hd (index μ) v)
    star := M.mapQ M o.star (null_star hF)
    rot :=
      { toFun g := M.mapQ M (o.rot g) (null_rot hF g)
        map_one' := by ext v; simp
        map_mul' g h := by ext v; simp }
    δ α := M.mapQ M (δ α) (fun {v} => hδ α v)
    δb α := -M.mapQ M (δstar α) (fun {v} => hδstar α v)
    Q := 0
    Qb := 0
    a := 2
    r := N.r
    rb := 0
    φ := M.mkQ (j (unit (.bilinear true)))
    φb := M.mkQ (j (unit (.bilinear false)))
    R μ := M.mkQ (N.R μ)
    J μ α := M.mkQ (N.J μ α)
    Jb μ α := -(sg μ • M.mkQ (o.star (N.J μ α)))
    Θ μ ν := M.mkQ (N.Θ μ ν) }

end

/-- Quotienting by the labels with zero field gives a frame without any assumption on charges or uniqueness of the vacuum. -/
theorem frameNode : FrameNode := by
  intro V _ _ o j d δ δstar N F hF hr hd hδ hδstar
  let M := null hF
  refine ⟨theory hF hr j d δ δstar N hd hδ hδstar, ⟨{
    i := LinearIsometryEquiv.refl ℂ F.H
    q := M.mkQ
    surjective := M.mkQ_surjective
    kernel v := Submodule.Quotient.mk_eq_zero M
    vacuum := rfl
    trans _ _ := rfl
    lor _ _ := rfl
    field := ?_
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
    Θ _ _ := rfl }⟩⟩
  intro v f h hf ψ χ hχ
  have e1 : pull h = f := by
    ext x
    obtain ⟨y, rfl⟩ := pt.surjective x
    exact (pull_apply h y).trans (hf y)
  have e2 : χ = dom hF hr ψ := Subtype.ext hχ
  subst χ
  subst f
  change ((dom hF hr).conj (F.field v (pull h)) (dom hF hr ψ) : F.H) = (F.field v (pull h) ψ : F.H)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, dom_coe]

end GapAverage.Frames
