import WardDag.Model
/-! What the clauses of `Model` fix: smears, forms, parity and tests of every name. From review E. -/
open GoT GoT.Ward MeasureTheory
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GoT.WardLib.ModelPinned
variable {T : Theory}

/-- Every compact smear of every name is fixed by `T`. -/
theorem smear_pinned (M : Model T) (p : Bool) (V : T.L) (z : ℂ) (f : Test) (hf : HasCompactSupport ⇑f)
    (v : M.J.resolution.smooth) (u : T.U.smooth) (e : (v : T.H) = u) :
    ((M.Z.fields.smear (p, lab T V z) f).act v : T.H) = ext T (part T p V, if p then 0 else z) f u := by
  have a := congrArg (fun A : Module.End ℂ M.J.resolution.smooth => (A v : T.H)) (M.C.sample f hf p (lab T V z))
  have d : f = (M.C.test f).1.1 + Complex.I • (M.C.test f).2.1 := by
    ext x; simpa using M.test f x
  rw [M.label] at a
  change (M.F.smear (M.C.test f).1 p (lab T V z) v : T.H) +
    Complex.I • (M.F.smear (M.C.test f).2 p (lab T V z) v : T.H) = _ at a
  rw [M.smear _ p V z v u e, M.smear _ p V z v u e] at a
  refine Eq.trans a.symm ?_
  conv_rhs => rw [d]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rfl

theorem read_unique {f g : E4 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k : Test, HasCompactSupport ⇑k → ∫ x, k x * f x = ∫ x, k x * g x) : f = g := by
  have : ∀ᵐ x : E4, f x - g x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg).locallyIntegrable fun k hk hc => ?_
    let k' : Test := XuGap.compactSchwartz (f := fun x => (k x : ℂ))
      (Complex.ofRealCLM.contDiff.comp hk) (hc.comp_left (g := Complex.ofReal) (by simp))
    have hc' : HasCompactSupport ⇑k' := hc.comp_left (g := Complex.ofReal) (by simp)
    have e := h k' hc'
    have i1 : Integrable fun x => k' x * f x :=
      (k'.continuous.mul hf).integrable_of_hasCompactSupport hc'.mul_right
    have i2 : Integrable fun x => k' x * g x :=
      (k'.continuous.mul hg).integrable_of_hasCompactSupport hc'.mul_right
    rw [← sub_eq_zero, ← integral_sub i1 i2] at e
    rw [← e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ((k x : ℝ) • (f x - g x) : ℂ) = (k x : ℂ) * f x - (k x : ℂ) * g x
    rw [Complex.real_smul]; ring
  have := (Continuous.ae_eq_iff_eq (volume : Measure E4) (hf.sub hg) continuous_const).mp this
  funext x
  exact sub_eq_zero.mp (congrFun this x)

/-- The point form of every name, dead or not, is fixed by `T`: any two models have the same forms. -/
theorem form_pinned (M M' : Model T) (i : Bool × Lab T) (x : E4)
    (u v : T.U.smooth) (u₁ v₁ : M.J.resolution.smooth) (u₂ v₂ : M'.J.resolution.smooth)
    (a₁ : (u₁ : T.H) = u) (c₁ : (v₁ : T.H) = v) (a₂ : (u₂ : T.H) = u) (c₂ : (v₂ : T.H) = v) :
    (M.Z.fields.form i).read x u₁ v₁ = (M'.Z.fields.form i).read x u₂ v₂ := by
  obtain ⟨p, l⟩ := i
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  refine congrFun (read_unique ((M.Z.fields.form _).continuous _ _) ((M'.Z.fields.form _).continuous _ _)
    fun k hk => ?_) x
  rw [← M.Z.fields.sample _ k hk, ← M'.Z.fields.sample _ k hk]
  erw [smear_pinned M p V z k hk v₁ v c₁, smear_pinned M' p V z k hk v₂ v c₂, a₁, a₂]

/-- The class of `V + z · 1` names the field `(p, ·)`: `pointLabels` for every model. -/
theorem parity_pinned (M M' : Model T) : M.Z.fields.parity = M'.Z.fields.parity := by
  funext i; rw [M.parity, M'.parity]
/-- `C.test` is fixed. -/
theorem test_pinned (M M' : Model T) (f : Test) : M.C.test f = M'.C.test f := by
  have h (x) := (M.test f x).symm.trans (M'.test f x)
  have r (g : RealTest) (x) : (g.1 x).im = 0 := Complex.conj_eq_iff_im.mp (g.2 x)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext x
  · have := congrArg Complex.re (h x)
    refine Complex.ext ?_ (by rw [r, r])
    simpa [r] using this
  · have := congrArg Complex.im (h x)
    refine Complex.ext ?_ (by rw [r, r])
    simpa [r] using this
end GoT.WardLib.ModelPinned
