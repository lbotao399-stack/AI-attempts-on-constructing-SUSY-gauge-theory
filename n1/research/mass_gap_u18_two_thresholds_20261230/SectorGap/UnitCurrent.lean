import WardProof.FieldsModel
import WardProof.MultipletModel
import WardProof.ModelExists
import WardProof.ChargeExists

/-!
# Keeping the actual current normalization

Specializations of WardDag/MultipletModel.lean and the proofs in
WardProof/{MultipletModel,ModelExists,ChargeExists}.lean at
3eff9b49f71c7342e4506a3a77fe5f5326bd45fb. Those construction proofs
use c = 1, κ = 2c, but their public existential statements forget both
equalities. Retain the witnesses. No rescaling of the physical fields
or translation generators is made.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory GoT
namespace SectorGap.UnitCurrent
open GoT.Ward GoT.WardLib.ModelLabels GoT.WardLib.ModelCharges GoT.WardLib.MultipletMaps
open GoT.MultipletModel
set_option maxHeartbeats 1000000

def UnitMultiplet : Prop := ∀ T : Theory, SYM T → ∀ (b : Base T)
  (Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T)), FieldPins b Φ →
  ∃ F : XuGap.PointMultiplet Φ.susy (Lab T) RealTest,
    (∀ f p V z (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
      (F.smear f p (lab T V z) v : T.H) = ext T (part T p V, if p then 0 else z) f.1 u) ∧
    (∀ f (v : b.J.resolution.smooth) (u : T.U.smooth), (v : T.H) = u →
      ((F.fz f).scalar v : T.H) = T.field T.φb f.1 u) ∧
    (∀ i j, F.J i j = lab T ((1 : ℂ) • ∑ β', ∑ β, (eps i β' * eps j β) • T.bi T.R β β') 0) ∧
    ∃ B ∈ T.dim 8, F.Bstar = lab T B 0 ∧
      (∀ (z : ℂ) (A : SL2), A.1 = !![z, 0; 0, z⁻¹] → ∀ D, T.rot (A, D) B = z ^ 4 • B) ∧
      ∀ (t : ℂ) (A : SL2), A.1 = !![1, t; 0, 1] → T.rot (A, 1) B = B

theorem build (LA : Stmt.LabelAlgebra) (AR : Stmt.AxialReal) (_ : Stmt.StaticField)
    (_ : Stmt.VacuumValue) (_ : Stmt.OppositeCurl) (S2 : Ward.SpinTwoTable) : UnitMultiplet := by
  intro T h b Φ H
  obtain ⟨τ, τd, τr, τh, τc⟩ := S2 T h
  set B := τ (mono 4 ![1, 0]) with hB
  have parB : T.par B = B := by
    rw [Theory.par, hB, τr]
    congr 1
    funext i
    fin_cases i <;> simp [mono, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  set k : ℂ := (-1 / (2 * cx T)) * (-I) with hk
  have parkB : T.par (k • B) = k • B := by rw [map_smul, parB]
  let F : XuGap.PointMultiplet Φ.susy (Lab T) RealTest :=
    { fz := fz h H AR
      cX := cx T
      common := fun _ => rfl
      smear := fun f p => sm b h f.1 p
      detects := fun e => detects b h e
      Q := LQ h
      bar := LB h
      deriv := LD h
      hQ := fun f t i v => smear_Q h H f.1 t i v
      hbar := fun f t i v => smear_bar h H f.1 t i v
      hd := fun f t i j v => smear_deriv h H f.1 t i j v
      J := fun i j => lab T (UJ T 1 i j) 0
      X := cx T • lab T T.φb 0
      Xstar := conj (cx T) • lab T (T.star T.φb) 0
      Bstar := lab T (k • B) 0
      hJ := fun f t i j => by
        cases t
        · rfl
        · exact (sm_even h f.1 (par_UJ h _ _ _)).2
      hX := fun f t => by
        cases t
        · change sm b h f.1 false _ = cx T • sm b h f.1 false _ + (0 : ℂ) • 1
          rw [map_smul, zero_smul, add_zero]
        · change sm b h f.1 true _ = 0
          rw [map_smul, (sm_even h f.1 (par_φb h)).2, smul_zero]
      hStar := fun f t => by
        cases t
        · change sm b h f.1 false _ = conj (cx T) • sm b h f.1 false _ + (conj (0 : ℂ)) • 1
          rw [map_smul, map_zero, zero_smul, add_zero]
        · change sm b h f.1 true _ = 0
          rw [map_smul, (sm_even h f.1 (par_star h (par_φb h))).2, smul_zero]
      hEven := fun f => (sm_even h f.1 parkB).2
      curl := fun f => by
        have e (j V) := smear_bar h H f.1 true j (lab T V 0)
        have d (i j V) := smear_deriv h H f.1 true i j (lab T V 0)
        simp only [Bool.not_true] at e
        change Φ.susy.deriv 1 0 ((-1 / (2 * cx T)) • Φ.susy.dotted 0 false (sm b h f.1 false (lab T (UJ T 1 0 0) 0))) -
          Φ.susy.deriv 0 0 ((-1 / (2 * cx T)) • Φ.susy.dotted 0 false (sm b h f.1 false (lab T (UJ T 1 1 0) 0))) = _
        rw [← e, ← e, ← e, map_smul, map_smul, LB_lab, LB_lab, LB_lab, ← d, ← d, LD_lab LA, LD_lab LA,
          ← (sm b h f.1 true).map_smul, ← (sm b h f.1 true).map_smul]
        refine ((sm b h f.1 true).map_sub _ _).symm.trans (congrArg _ ?_)
        rw [lab_smul, lab_smul, lab_sub, ← smul_sub, curlMatch h, sub_self, (bars _ _).1, τc,
          smul_smul, (T.δ 0).map_smul, smul_smul]
        congr 2
        rw [hk]; ring }
  refine ⟨F, ?_, ?_, (fun i j => ?_), k • B, (T.dim 8).smul_mem _ (τd _), rfl, ?_, ?_⟩
  · intro f p V z v u e
    change (sm b h f.1 p (lab T V z) v : T.H) = _
    rw [sm_lab, tr_apply b _ v u e]
  · intro f v u e
    change (sm b h f.1 false (lab T T.φb 0) v : T.H) = _
    rw [(sm_even h f.1 (par_φb h)).1, tr_apply b _ v u e]
  · change lab T (UJ T 1 i j) 0 = _
    rfl
  · intro z A hA D
    rw [map_smul, hB, τr, hA, smul_comm (z ^ 4) k, ← map_smul τ (z ^ 4)]
    congr 2
    funext i
    fin_cases i <;> simp [mono, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t A hA
    rw [map_smul, τh.2 t A hA]

/-- Attach the unit-normalized multiplet while retaining a property of
the exact sector. The second application keeps the U18 registry itself. -/
theorem attach (h4 : UnitMultiplet) {T : Theory} (h : SYM T) (b : Base T)
    (Z : XuGap.ContinuumSector b.J SL2 (Bool × Lab T))
    (hA : ActionPins b Z.action) (hΦ : FieldPins b Z.fields)
    (R : ∀ a : Base T, XuGap.ContinuumSector a.J SL2 (Bool × Lab T) → Prop)
    (hR : R b Z) :
    ∃ M : Model T, M.c = 1 ∧ R M.toBase M.Z := by
  obtain ⟨F, hs, hc, hJ, hB⟩ := h4 T h b Z.fields hΦ
  refine ⟨{ toBase := b, Z := Z, lor := hA.lor, position := hA.position, vacuum := hΦ.vacuum, grade := hΦ.grade
            parity := hΦ.parity, Q := hΦ.Q, bar := hΦ.bar, F := F, smear := hs
            C := { test := fun f => (ModelExists.reT f, ModelExists.imT f), label := Prod.mk, sample := ?_ }
            label := fun _ _ => rfl, test := ?_, scalar := hc, c := 1, c_ne := one_ne_zero,
            current := by simpa only [Complex.ofReal_one] using hJ, top := hB }, rfl, hR⟩
  · intro f hf p v
    obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine LinearMap.ext fun v => Subtype.ext ?_
    have e : (v : T.H) = ((⟨v, b.smooth ▸ v.2⟩ : T.U.smooth) : T.H) := rfl
    have a := hs (ModelExists.reT f) p V z v _ e
    have a' := hs (ModelExists.imT f) p V z v _ e
    have a'' := hΦ.smear f hf p V z v _ e
    change (F.smear (ModelExists.reT f) p (lab T V z) v : T.H) + I • (F.smear (ModelExists.imT f) p (lab T V z) v : T.H) =
      ((Z.fields.smear (p, lab T V z) f).act v : T.H)
    rw [a, a', a'']
    conv_rhs => rw [ModelExists.reim f]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rfl
  · intro f x
    have := congrArg (fun g : Test => g x) (ModelExists.reim f)
    simpa using this

theorem choose (h1 : Ward.LorentzModel)
    (PF : Stmt.PointField) (PB : Stmt.PointBlocks) (AA : Stmt.AdjointAlgebra)
    (h3 : Ward.SectorModel)
    (h4 : UnitMultiplet) :
    ∀ (T : Theory) (h : SYM T) (b : Base T), ∃ M : Model T, M.toBase = b ∧ M.c = 1 ∧
      FieldPins M.toBase M.Z.fields ∧
      ∀ p v, M.Z.fields.conjugate (p,v) = (p,WardProof.FieldsModel.st h v) := by
  intro T h b
  obtain ⟨A, hA⟩ := h1 T h b
  obtain ⟨Φ,hΦ,conjugate⟩ : ∃ Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T),
      FieldPins b Φ ∧ ∀ p v, Φ.conjugate (p,v) = (p,WardProof.FieldsModel.st h v) :=
    ⟨WardProof.FieldsModel.fields b PF PB AA h, WardProof.FieldsModel.pins b PF PB AA h,
      fun _ _ => rfl⟩
  obtain ⟨Z, rfl, rfl⟩ := h3 T h b A Φ hA hΦ
  obtain ⟨M,hu,he,hf,hc⟩ := attach h4 h b Z hA hΦ
    (fun a Y => a = b ∧ FieldPins a Y.fields ∧
      ∀ p v, Y.fields.conjugate (p,v) = (p,WardProof.FieldsModel.st h v))
    ⟨rfl,hΦ,conjugate⟩
  exact ⟨M,he,hu,hf,hc⟩

open Ward WardLib ModelCharges StressCharge XuGap.NativeSchwartz WardProof.ChargeExists in
theorem charge (LA : Stmt.LabelAlgebra) (SO : Ward.StressOrdinary) (_ : Ward.Dictionary) :
    ∀ T : Theory, SYM T → ∀ M : Model T, M.c = 1 →
      weakNormalization M.C 2 := fun T h M hm => by
  have kappa : 2 * M.c = 2 := by rw [hm,mul_one]
  rw [← kappa]
  rintro ⟨p, l⟩ g hg j u v ε he b
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  obtain ⟨r, h1, hb, hS⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop b).and
    (SO T h j (part T p V) g hg))).exists
  refine ⟨r, hb, ?_⟩
  suffices e : stressAction M.C (2 * M.c) (p, lab T V z) g j r = momentumAction (Z := M.Z) (p, lab T V z) g j by
    erw [e, dist_self]; exact he
  refine LinearMap.ext fun x => Subtype.ext ?_
  let A := (M.Z.fields.smear (p, lab T V z) g).act
  let X := stressForm M.C (2 * M.c) j 0 (fixedWindow r)
  have hA (y) : low M (A y) = T.field (part T p V) g (low M y) + ((if p then 0 else z) * ∫ x, g x) • low M y :=
    Subtype.ext ((ModelPinned.smear_pinned M p V z g hg y (low M y) rfl).trans (by rw [ext_apply]))
  have hX (y) : low M (X y) = T.field (T.momentumDensity j) (win r h1) (low M y) :=
    Subtype.ext (stress_eq LA h M j r h1 y)
  have hP (y) : low M (M.Z.fields.raisedP j y) = T.U.P j (low M y) := Subtype.ext (raised h M j y)
  have k := congrArg (fun B : Module.End ℂ T.U.smooth => B (low M x)) (hS (win r h1) (win_profile r h1))
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at k
  have k' : low M (X (A x)) - low M (A (X x)) =
      low M (M.Z.fields.raisedP j (A x)) - low M (A (M.Z.fields.raisedP j x)) := by
    simp only [hA, hX, hP, map_add, map_smul]
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, k]
  have k'' := congrArg (fun y : T.U.smooth => (I : ℂ) • (y : T.H)) k'
  exact k''

end SectorGap.UnitCurrent

#print axioms SectorGap.UnitCurrent.build
#print axioms SectorGap.UnitCurrent.attach
#print axioms SectorGap.UnitCurrent.choose
#print axioms SectorGap.UnitCurrent.charge
