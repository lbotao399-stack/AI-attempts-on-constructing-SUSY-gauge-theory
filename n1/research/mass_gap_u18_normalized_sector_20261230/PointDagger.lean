import PhysicalSector.Charge
import XuGap.HookPhases
import XuGap.FieldNames

/-! Adjoint on both parity projections of the model's quotient labels.
No adjoint on a space of formal representatives is assumed. -/
noncomputable section
open MeasureTheory GoT GoT.Ward GoT.WardLib.ModelCharges XuGap
open scoped InnerProductSpace ComplexConjugate
namespace PhysicalSector

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {S : Superalgebra D} {V τ : Type} [AddCommGroup V] [Module ℂ V]

theorem derivative_adjoint (S : Superalgebra D) (i j : Fin 2)
    {X Y : Module.End ℂ D} (a : CoreAdjoint X Y) :
    CoreAdjoint (S.deriv i j X) (S.deriv j i Y) := by
  have q : CoreAdjoint (S.Q i) (S.bar i) := S.adj i
  have b : CoreAdjoint (S.bar j) (S.Q j) := S.adj_bar j
  have P : CoreAdjoint (bispinor S.P i j) (bispinor S.P j i) := by
    have k := (q.mul b).add (b.mul q)
    rw [S.mixed, S.mixed] at k
    intro x y
    specialize k x y
    simpa only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, map_ofNat,
      mul_right_inj' (two_ne_zero : (2 : ℂ) ≠ 0)] using k
  simpa only [Superalgebra.deriv, translationAction, LinearMap.smul_apply, Complex.conj_I,
    neg_smul, smul_neg, neg_neg] using (P.even a).factor Complex.I

theorem of_test_adjoint (F : PointMultiplet S V τ)
    (e : ∀ v, ∃ w, ∀ f t, CoreAdjoint (F.smear f t v) (F.smear f t w)) :
    ∃ L : V →ₛₗ[starRingEnd ℂ] V, FieldDagger F L := by
  choose L adj using e
  let A : V →ₛₗ[starRingEnd ℂ] V := {
    toFun := L
    map_add' := by
      intro v w
      apply F.detects
      intro f t
      apply (adj (v+w) f t).unique
      rw [map_add, map_add]
      exact (adj v f t).add (adj w f t)
    map_smul' := by
      intro c v
      apply F.detects
      intro f t
      apply (adj (c • v) f t).unique
      rw [map_smul, map_smul]
      exact (adj v f t).factor c }
  refine ⟨A, fun f t v => adj v f t, ?_⟩
  intro i j v
  apply F.detects
  intro f t
  apply (adj (F.deriv i j v) f t).unique
  rw [F.hd, F.hd]
  exact derivative_adjoint S i j (adj v f t)

variable {T : Theory} (M : Model T)

theorem field_dagger (h : SYM T) :
    ∃ L : Lab T →ₛₗ[starRingEnd ℂ] Lab T, FieldDagger M.F L := by
  apply of_test_adjoint
  intro v
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨lab T (T.star V) (conj z), ?_⟩
  intro f p x y
  have sp : T.star (T.par V) = T.par (T.star V) := star_rot_lor h (-1) (-1) conj_neg_one V
  have sm : T.star (part T p V) = part T p (T.star V) := by
    cases p <;> simp [part, sp, map_ofNat]
  have real : conj (∫ u, f.1 u) = ∫ u, f.1 u := by
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall f.2)
  have hv := h.field_star (part T p V) f.1 f.1 (fun u => (f.2 u).symm) (low M x) (low M y)
  rw [sm] at hv
  have adj := congrArg (starRingEnd ℂ) hv
  rw [inner_conj_symm, inner_conj_symm] at adj
  change ⟪(M.F.smear f p (lab T V z) x : T.H), (y : T.H)⟫_ℂ =
    ⟪(x : T.H), (M.F.smear f p (lab T (T.star V) (conj z)) y : T.H)⟫_ℂ
  rw [M.smear f p V z x (low M x) rfl, M.smear f p (T.star V) (conj z) y (low M y) rfl,
    ext_apply, ext_apply]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, map_mul, real, apply_ite (conj : ℂ →+* ℂ), map_zero]
  exact congrArg (fun z' : ℂ => z' + _) adj

theorem exhausts : M.C.exhausts := by
  rintro ⟨p, v⟩
  refine ⟨v, fun f hf => ?_⟩
  rw [M.parity]
  exact (M.C.sample f hf p v).trans (by rw [M.label])

#print axioms PhysicalSector.derivative_adjoint
#print axioms PhysicalSector.of_test_adjoint
#print axioms PhysicalSector.field_dagger
#print axioms PhysicalSector.exhausts
end PhysicalSector
