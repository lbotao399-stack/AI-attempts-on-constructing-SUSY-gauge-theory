import GoT.Compat
import GoT.Lib.Terms

/-!
# Operators that commute with translations

Smears as bounded operators, tests of smooth vectors against smooth vectors, and: a graded derivation
of the fields that annihilates the vacuum and has a formal adjoint commutes with translations.
From the proof of `ChargeBound`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.Move

section Rep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H)

theorem trans_zero (v : H) : U.trans 0 v = v := by
  have h := U.trans_add 0 0 v
  rw [add_zero] at h
  exact ((U.trans 0).injective h).symm

theorem inner_trans (x : E4) (v w : H) : ⟪w, U.trans x v⟫_ℂ = ⟪U.trans (-x) w, v⟫_ℂ := by
  rw [← (U.trans (-x)).inner_map_map w, ← U.trans_add, neg_add_cancel, trans_zero]

/-- A smooth vector that is orthogonal to all smooth vectors is zero. -/
theorem eq_zero_of_weak {v : H} (hv : v ∈ U.smooth) (h : ∀ w : U.smooth, ⟪(w : H), v⟫_ℂ = 0) :
    v = 0 := inner_self_eq_zero.mp (h ⟨v, hv⟩)

/-- Equality of smooth vectors may be tested on smooth vectors. -/
theorem ext_weak {v v' : U.smooth} (h : ∀ w : U.smooth, ⟪(w : H), (v : H)⟫_ℂ = ⟪(w : H), (v' : H)⟫_ℂ) :
    v = v' := by
  refine sub_eq_zero.mp (Subtype.ext (eq_zero_of_weak U (v - v').2 fun w => ?_))
  rw [Submodule.coe_sub, inner_sub_right, h, sub_self]

/-- `∫ f(x) U(x) dx` as a bounded operator. -/
def smear (f : Test) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, f x • U.trans x v
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (U.smear_integrable f v) (U.smear_integrable f w)
      map_smul' := fun c v => by
        simp only [map_smul, smul_comm _ c, RingHom.id_apply]
        exact integral_smul c _ }
    (∫ x, ‖f x‖) fun v => by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_smul, LinearIsometryEquiv.norm_map]
      exact integral_mul_const _ _

theorem smear_apply (f : Test) (v : H) : smear U f v = ∫ x, f x • U.trans x v := rfl

/-- Smears commute with translations. -/
theorem trans_smear [CompleteSpace H] (f : Test) (y : E4) (v : H) :
    U.trans y (smear U f v) = smear U f (U.trans y v) := by
  have e := (U.trans y).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (U.smear_integrable f v)
  refine Eq.trans e.symm (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change U.trans y (f x • U.trans x v) = f x • U.trans x (U.trans y v)
  rw [map_smul, ← U.trans_add, ← U.trans_add, add_comm]

/-- Smears of smooth vectors are smooth. -/
theorem smear_mem [CompleteSpace H] (f : Test) {v : H} (hv : v ∈ U.smooth) :
    smear U f v ∈ U.smooth := by
  change ContDiff ℝ ∞ fun y => U.trans y (smear U f v)
  simp only [trans_smear]
  exact ((smear U f).restrictScalars ℝ).contDiff.comp
    (show ContDiff ℝ ∞ fun y => U.trans y v from hv)

/-- An operator on smooth vectors with a formal adjoint that commutes with translations keeps
the bands. -/
theorem low_of_comm [CompleteSpace H] (A B : Module.End ℂ U.smooth)
    (adj : ∀ v w : U.smooth, ⟪(w : H), (A v : H)⟫_ℂ = -⟪(B w : H), (v : H)⟫_ℂ)
    (comm : ∀ x v, A (U.move x v) = U.move x (A v)) (E : ℝ) (v : U.smooth)
    (hv : (v : H) ∈ U.low E) : (A v : H) ∈ U.low E := by
  intro f hf
  refine eq_zero_of_weak U (smear_mem U f (A v).2) fun w => ?_
  change ⟪(w : H), ∫ x, f x • U.trans x (A v : H)⟫_ℂ = 0
  rw [← integral_inner (U.smear_integrable f _)]
  have k (x : E4) : ⟪(w : H), f x • U.trans x (A v : H)⟫_ℂ =
      -⟪(B w : H), f x • U.trans x (v : H)⟫_ℂ := by
    have c : U.trans x (A v : H) = (A (U.move x v) : H) := by rw [comm]; rfl
    rw [inner_smul_right, inner_smul_right, c, adj, mul_neg]
    rfl
  simp only [k]
  rw [integral_neg, integral_inner (U.smear_integrable f _), hv f hf, inner_zero_right, neg_zero]

end Rep

variable {T : Theory}

theorem move_field (h : Core T) (V : T.L) (g : Test) (x : E4) (v : T.U.smooth) :
    T.U.move x (T.field V g v) = T.field V (g.compSubConstCLM ℂ x) (T.U.move x v) :=
  Subtype.ext (h.field_trans V x g _ (fun y => by simp) v)

theorem move_vac (h : Core T) (x : E4) : T.U.move x T.Ω = T.Ω := Subtype.ext (h.vacuum_trans x)

theorem move_add (x : E4) (v w : T.U.smooth) : T.U.move x (v + w) = T.U.move x v + T.U.move x w :=
  Subtype.ext (map_add (T.U.trans x) (v : T.H) w)

theorem move_smul (x : E4) (c : ℂ) (v : T.U.smooth) : T.U.move x (c • v) = c • T.U.move x v :=
  Subtype.ext (map_smul (T.U.trans x) c (v : T.H))

/-- `Q̄_α = -Q_α*`, read from the other side. -/
theorem star_charge (h : Core T) (α) (v w : T.U.smooth) :
    ⟪(w : T.H), (T.Q α v : T.H)⟫_ℂ = -⟪(T.Qb α w : T.H), (v : T.H)⟫_ℂ := by
  rw [← inner_conj_symm, ← neg_eq_iff_eq_neg.mpr (h.charge_star α w v), map_neg, inner_conj_symm]

/-- Local vectors are dense in the smooth vectors: two bounded functionals that agree on local
vectors agree on smooth vectors. -/
theorem eq_of_local (h : Core T) (F G : T.H →L[ℂ] ℂ)
    (e : ∀ v ∈ T.localVectors, F (v : T.H) = G (v : T.H)) (v : T.U.smooth) :
    F (v : T.H) = G (v : T.H) := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun s s0 => ?_))
  obtain ⟨w, hw, b⟩ := h.cyclic v 0 (s / (‖F - G‖ + 1)) (by positivity)
  have b' : ‖(v : T.H) - (w : T.H)‖ < s / (‖F - G‖ + 1) := by
    simpa [PoincareRep.energy] using b
  have k : F (v : T.H) - G (v : T.H) = (F - G) ((v : T.H) - (w : T.H)) := by
    simp only [map_sub, GoT.sub_apply, e w hw]
    ring
  rw [k, zero_add]
  refine ((F - G).le_opNorm _).trans ?_
  rw [lt_div_iff₀ (by positivity)] at b'
  nlinarith [norm_nonneg (F - G), norm_nonneg ((v : T.H) - (w : T.H))]

/-- An operator that annihilates the vacuum and acts on fields by a graded commutator commutes with
translations on local vectors. -/
theorem comm_local (h : Core T) (A : Module.End ℂ T.U.smooth) (d : Module.End ℂ T.L)
    (A0 : A T.Ω = 0)
    (var : ∀ V (g : Test), A * T.field V g - T.field (T.par V) g * A = T.field (d V) g) (x : E4) :
    ∀ v ∈ T.localVectors, A (T.U.move x v) = T.U.move x (A v) := by
  have mv0 : T.U.move x (0 : T.U.smooth) = 0 := Subtype.ext (map_zero (T.U.trans x))
  have var' (V) (g : Test) (u : T.U.smooth) :
      A (T.field V g u) = T.field (T.par V) g (A u) + T.field (d V) g u := by
    have := congrArg (fun B : Module.End ℂ T.U.smooth => B u) (var V g)
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    rw [← this]; abel
  intro v hv
  refine Submodule.span_induction (p := fun v _ => A (T.U.move x v) = T.U.move x (A v))
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨l, -, rfl⟩
    induction l with
    | nil => simp [move_vac h, A0, mv0]
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rw [move_field h, var', var', ih, move_add, move_field h, move_field h]
  · show A (T.U.move x 0) = T.U.move x (A 0)
    rw [mv0, map_zero, mv0]
  · intro a b _ _ ha hb; show A _ = T.U.move x (A _); rw [move_add, map_add, ha, hb, map_add, move_add]
  · intro c a _ ha; show A _ = T.U.move x (A _); rw [move_smul, map_smul, ha, map_smul, move_smul]

/-- The same on all smooth vectors, if there is a formal adjoint. -/
theorem comm_smooth (h : Core T) (A B : Module.End ℂ T.U.smooth)
    (adj : ∀ v w : T.U.smooth, ⟪(w : T.H), (A v : T.H)⟫_ℂ = -⟪(B w : T.H), (v : T.H)⟫_ℂ)
    (x : E4) (loc : ∀ v ∈ T.localVectors, A (T.U.move x v) = T.U.move x (A v)) (v : T.U.smooth) :
    A (T.U.move x v) = T.U.move x (A v) := by
  refine ext_weak T.U fun w => ?_
  have l (v : T.U.smooth) : ⟪(w : T.H), (A (T.U.move x v) : T.H)⟫_ℂ =
      innerSL ℂ (-(T.U.trans (-x) (B w : T.H))) (v : T.H) := by
    rw [adj, innerSL_apply, inner_neg_left, ← inner_trans]; rfl
  have r (v : T.U.smooth) : ⟪(w : T.H), (T.U.move x (A v) : T.H)⟫_ℂ =
      innerSL ℂ (-(B (T.U.move (-x) w) : T.H)) (v : T.H) := by
    change ⟪(w : T.H), T.U.trans x (A v : T.H)⟫_ℂ = _
    rw [inner_trans, innerSL_apply, inner_neg_left]
    exact adj v (T.U.move (-x) w)
  rw [l, r]
  exact eq_of_local h _ _ (fun v hv => by rw [← l, ← r, loc v hv]) v

end GoT.Move
