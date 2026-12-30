import LatticeDag.Split.Charges.All
import LatticeDag.Split.Charges.List
import LatticeDag.Split.Charges.Dilation

/-!
# The leaves of the charges for one chirality

The reflection of the time axis gives the other chirality: `CurrentSpin` for `J̄`, `Q̄Q̄ R = 0`, and the total variation with `Q̄`.
`Q_α Q_β + Q_β Q_α = 0` on `R` follows by rotations from `Q_0 Q_0 R = 0`.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.NameList

open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels LatticeDag.Decay LatticeDag.Action

/-! ## The leaves -/

/-- **Leaf, core.** `J` is a vector-spinor under the rotations of the labels.
Source: OA `overlap_supercharge_algebra_dec25.md` Theorem 5 (38), (39). -/
def CurrentSpinHalf (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → ∀ (A B : SL2) γ b b',
  (P.limit s).T.rot (A, B) ((P.limit s).T.bi (fun μ => (P.limit s).T.J μ γ) b b') =
    ∑ c, ∑ c', ∑ γ', ((A⁻¹).1 b c * (B⁻¹).1 b' c' * (A⁻¹).1 γ γ') • (P.limit s).T.bi (fun μ => (P.limit s).T.J μ γ') c c'

/-- **Leaf, core.** The square of one charge is zero on the axial current `R`.
Source: OA `overlap_supercharge_algebra_dec25.md` Theorem 1 (15), for the one field `R` and `α = β = 0`. -/
def RSquareHalf (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → ∀ μ, (P.limit s).T.δ 0 ((P.limit s).T.δ 0 ((P.limit s).T.R μ)) = 0

/-- Not a hypothesis of the final theorems any more: `totalAtRealTime` proves what they need of it from the closed leaf `Action.TotalFromCharge`.
With zero vacuum energy the sum over the fields of a word, with the variation of one field each, has the value zero. For `Q` only.
Source: OA `overlap_schedule_symmetry_dec26.md` Theorem 2 (a), (3): "$\sum_i\pm\,\omega\big(\overline O(V_1;g_1)\cdots\overline O(\mathsf Q_\alpha V_i;g_i)
\cdots\overline O(V_n;g_n)\big)=0$". -/
def TotalVariationHalf (P : Programme) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitA s q e ω → ∀ α w, SepA (tests w) → varied ((P.limit s).T.δ α) ω [] w = 0

/-! ## The adjoint of a word -/

variable {T : Theory}

/-- The adjoint word. -/
def adjWord {k : ℕ} (w : Fin k → T.L × Test) : Word T.L := List.ofFn fun b => (T.star (w b.rev).1, FieldNodes.cj (w b.rev).2)

theorem wop_adj (h : Fields T) : ∀ {k : ℕ} (w : Fin k → T.L × Test) (v u : T.U.smooth),
    ⟪(wop T (List.ofFn w) v : T.H), (u : T.H)⟫_ℂ = ⟪(v : T.H), (wop T (adjWord w) u : T.H)⟫_ℂ
  | 0, w, v, u => by simp [wop, adjWord]
  | k + 1, w, v, u => by
    have e : adjWord w = adjWord (fun b : Fin k => w b.succ) ++ [(T.star (w 0).1, FieldNodes.cj (w 0).2)] := by
      unfold adjWord
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [Fin.rev_castSucc, Fin.rev_last]
    rw [e, wop_append, List.ofFn_succ, wop_cons, Module.End.mul_apply, Module.End.mul_apply, field_left h, wop_adj h]
    simp [wop]

theorem vev_adj (h : Fields T) {k : ℕ} (w : Fin k → T.L × Test) : vev T (adjWord w) = conj (vev T (List.ofFn w)) := by
  have := wop_adj h w T.Ω T.Ω
  change _ = vev T (adjWord w) at this
  rw [← this, ← inner_conj_symm]; rfl

theorem cj_cj (f : Test) : FieldNodes.cj (FieldNodes.cj f) = f := by
  ext x; simp only [FieldNodes.cj_apply, Complex.conj_conj]

theorem cj_compact {f : Test} (h : HasCompactSupport f) : HasCompactSupport (FieldNodes.cj f) :=
  h.comp_left (g := conj) (map_zero _)

/-- **The total variation with `δ̄` is the adjoint of the total variation with `δ`.** -/
theorem total_mirror (h : Fields T) (ss : ∀ V, T.star (T.star V) = V) (ps : ∀ V, T.par (T.star V) = T.star (T.par V)) {δ δb : Module.End ℂ T.L}
    (sv : ∀ V, T.star (δ V) = δb (T.star (T.par V))) (t : ∀ l : Word T.L, (∀ p ∈ l, HasCompactSupport p.2) → varied δ (vev T) [] l = 0) :
    ∀ l : Word T.L, (∀ p ∈ l, HasCompactSupport p.2) → varied δb (vev T) [] l = 0 := by
  have pp : ∀ V, T.par (T.par V) = V := Xi.par_par
  intro l hl
  obtain ⟨k, w, rfl⟩ : ∃ (k : ℕ) (w : Fin k → T.L × Test), l = List.ofFn w := ⟨l.length, l.get, (List.ofFn_get l).symm⟩
  let v : Fin k → T.L × Test := fun b => (T.star (T.par (w b.rev).1), FieldNodes.cj (w b.rev).2)
  have hv := t (List.ofFn v) fun p hp => by
    obtain ⟨b, rfl⟩ := (List.mem_ofFn' _ _).1 hp
    exact cj_compact (hl _ ((List.mem_ofFn' _ _).2 ⟨b.rev, rfl⟩))
  rw [varied_ofFn] at hv ⊢
  simp only [List.nil_append] at hv ⊢
  have hv := congrArg conj hv
  rw [map_zero, map_sum, ← Equiv.sum_comp Fin.revPerm] at hv
  rw [← hv]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← vev_adj h]
  congr 1
  unfold adjWord
  refine congrArg List.ofFn (funext fun b => Prod.ext ?_ (by simp only [v, Fin.rev_rev, cj_cj]))
  simp only [varTuple, v, Fin.rev_rev, Fin.revPerm_apply, Fin.rev_lt_rev, Fin.rev_inj]
  rcases lt_trichotomy b a with g | g | g
  · rw [if_pos g, if_neg g.not_lt, if_neg g.ne, ss]
  · subst g; rw [if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl, sv, ps, ss, pp]
  · rw [if_neg g.not_lt, if_neg g.ne', if_pos g, ps, ss, pp]

/-! ## The square -/

/-- From `Q_0 Q_0 R = 0` to all pairs of charges, by rotations. -/
theorem square_of_half (sp : ChargeSpinT T) (rR : ∀ A B α β, T.rot (A, B) (T.bi T.R α β) = ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • T.bi T.R α' β')
    (z : ∀ μ, T.δ 0 (T.δ 0 (T.R μ)) = 0) (α β b b') : T.δ α (T.δ β (T.bi T.R b b')) + T.δ β (T.δ α (T.bi T.R b b')) = 0 := by
  have z' (b b') : T.δ 0 (T.δ 0 (T.bi T.R b b')) = 0 := by simp [Theory.bi, z]
  -- the square of `x₀ Q₀ + x₁ Q₁` for a row `x` of a matrix of `SL2` with rows `x, y`
  have key (x : Fin 2 → ℂ) (y : Fin 2 → ℂ) (d : x 0 * y 1 - x 1 * y 0 = 1) (b b') :
      ∑ i, ∑ j, (x i * x j) • T.δ i (T.δ j (T.bi T.R b b')) = 0 := by
    let M : SL2 := ⟨!![x 0, x 1; y 0, y 1], by rw [Matrix.det_fin_two_of]; exact d⟩
    have m (i) : (M⁻¹⁻¹).1 0 i = x i := by rw [inv_inv]; fin_cases i <;> rfl
    have r (V) : T.rot (M⁻¹, 1) (T.δ 0 V) = ∑ i, x i • T.δ i (T.rot (M⁻¹, 1) V) := by simp only [sp.spin, m]
    have back : T.rot (M⁻¹, 1) (T.rot (M, 1) (T.bi T.R b b')) = T.bi T.R b b' := by
      rw [← Module.End.mul_apply, ← map_mul, show ((M⁻¹, 1) : SL2 × SL2) * (M, 1) = 1 from Prod.ext (inv_mul_cancel M) (one_mul 1), map_one]; rfl
    have e : T.δ 0 (T.δ 0 (T.rot (M, 1) (T.bi T.R b b'))) = 0 := by simp only [rR, map_sum, map_smul, z', smul_zero, Finset.sum_const_zero]
    have e := congrArg (T.rot (M⁻¹, 1)) e
    rw [r, map_zero] at e
    simp only [r, back, map_sum, map_smul, Finset.smul_sum, smul_smul] at e
    exact e
  have k1 := key ![0, 1] ![-1, 0] (by simp) b b'
  have k2 := key ![1, 1] ![0, 1] (by simp) b b'
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_mul, mul_one, zero_smul, one_smul, zero_add,
    z'] at k1 k2
  rw [k1, add_zero] at k2
  fin_cases α <;> fin_cases β
  · change T.δ 0 (T.δ 0 _) + T.δ 0 (T.δ 0 _) = 0
    rw [z', add_zero]
  · exact k2
  · exact (add_comm _ _).trans k2
  · change T.δ 1 (T.δ 1 _) + T.δ 1 (T.δ 1 _) = 0
    rw [k1, add_zero]

/-! ## The other chirality -/

variable {P : Programme} {E : Euclid P}

theorem star_JJ (m : MirrorT T) (α a b) : T.star (T.bi (fun μ => T.J μ α) a b) = -T.bi (fun μ => T.Jb μ α) b a := by
  rw [star_bi (Y := fun μ => -T.Jb μ α) fun μ => by rw [m.J, smul_neg]]
  simp [Theory.bi, Finset.sum_neg_distrib]

/-- The complex conjugate matrix. -/
def conjM (X : SL2) : SL2 := ⟨X.1.map conj, by have := RingHom.map_det conj X.1; rw [X.2, map_one] at this; exact this.symm⟩

theorem conjM_inv (X : SL2) (i j) : conj ((conjM X)⁻¹.1 i j) = X⁻¹.1 i j := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [conjM]

theorem currentSpin_mirror (m : MirrorT T) (r : ∀ (A B : SL2) V, T.star (T.rot (conjM B, conjM A) V) = T.rot (A, B) (T.star V))
    (h : ∀ (A B : SL2) γ b b', T.rot (A, B) (T.bi (fun μ => T.J μ γ) b b') =
      ∑ c, ∑ c', ∑ γ', ((A⁻¹).1 b c * (B⁻¹).1 b' c' * (A⁻¹).1 γ γ') • T.bi (fun μ => T.J μ γ') c c') : CurrentSpinT T := by
  refine ⟨h, fun A B γ b b' => ?_⟩
  have e := r A B (T.bi (fun μ => T.J μ γ) b' b)
  rw [h, star_JJ m, map_neg] at e
  rw [← neg_inj, ← e]
  simp only [map_sum, LinearMap.map_smulₛₗ, map_mul, conjM_inv, star_JJ m, smul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun γ' _ => by congr 1; ring)

theorem square_mirror (m : MirrorT T) (sp : ChargeSpinT T) (sv : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V)))
    (rR : ∀ A B α β, T.rot (A, B) (T.bi T.R α β) = ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • T.bi T.R α' β')
    (h : ∀ α β b b', T.δ α (T.δ β (T.bi T.R b b')) + T.δ β (T.δ α (T.bi T.R b b')) = 0) : RSquareT T := by
  refine ⟨h, fun α β b b' => ?_⟩
  have pR (b b') : T.par (T.bi T.R b b') = T.bi T.R b b' := by
    have e := rR (-1) (-1) b b'
    rw [GoT.inv_neg_one] at e
    refine e.trans ?_
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]
  have k (α β) : T.star (T.δ α (T.δ β (T.bi T.R b' b))) = -T.δb α (T.δb β (T.bi T.R b b')) := by
    rw [sv, Charges.par_δ sp, pR, map_neg, map_neg, sv, pR, star_bi m.R]
  have e := congrArg T.star (h α β b' b)
  rw [map_add, k, k, map_zero, ← neg_add] at e
  exact neg_eq_zero.1 e

/-- Parity and adjoint of the labels commute. -/
theorem par_star_of_built {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (r : RotationClauses G o) (B : Built S G o M) (V : M.T.L) :
    M.T.par (M.T.star V) = M.T.star (M.T.par V) := by
  rw [← star_par_of_built r B V, Xi.par_par]

/-- **The total variation by `Q` of a product of fields has vacuum value zero**: the closed leaf `TotalFromCharge`, for the limit theories.
Its premise on the localized charge is the Ward identity at real time. -/
theorem totalAtRealTime (tc : TotalFromCharge) (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) (odd : Energy.OddCurrents P)
    (cons : Charges.CurrentConserved P) (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (cs : CurrentStar P) (s : Selection P.R)
    (e0 : EnergyZero (P.limit s).T) (α : Fin 2) :
    ∀ w : Word (P.limit s).T.L, (∀ p ∈ w, HasCompactSupport p.2) → varied ((P.limit s).T.δ α) (vev (P.limit s).T) [] w = 0 := by
  have B := built l c chosen s
  have ax : Axioms s.S (E.G s) (E.o s) := ⟨l.points s, l.trans s, l.rot s, l.der s, l.refl s, l.bound s⟩
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s B
  have r := rep_of_limit words s B strictMono_id he hω
  have w := ward s B.onto e0 id e _ strictMono_id he hω
  refine tc _ B.fields B.locality B.relativity e0 (par_star_of_built (l.rot s) B) α ((odd s).1 0 α).1 ((odd s).1 0 α).2 (cs s e0 α) fun V g f ρ τ R hd m hg => ?_
  exact ChargeWitness.commutator_of_vev B.fields _ _ _ _ _ _ fun a b ha hb =>
    real _ _ _ _ ax B _ _ (fun μ => ((odd s).1 μ α).1) ((cons s e0).1 α) _ r (w α).1 a b ha hb V f g ρ τ R hd m hg

/-- The leaves about the charges, smaller than `Action.CoreLeaves`: `mirror` is a condition on the list, and `spin`, `square` are for one chirality.
The total variation is not among them, it follows from `TotalFromCharge`. The flux of the dilation current is not among them, it follows from `Flow.LinearDilation`. -/
structure CoreLeaves (P : Programme) (n : Names) : Prop where
  -- names and choices
  dims : NameDims n
  mirror : MirrorNames n
  supplied : Supplied P
  -- the flux identity of the notes
  stress : StressWard P
  spin : CurrentSpinHalf P
  square : RSquareHalf P
  half : HalfMultiplet P
  act : ChargesAct P
  -- the running of the coupling
  small : SmallCluster P
  running : RunningWitness P

theorem chargeLeaves_of_core (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P}
    (ad : AdjointIsReflection E D) (re : OneMap.Renorm X D) {n : Names}
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (named : Named P n)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (dil : Flow.LinearDilation) (parity : OneMap.ParityOfLabels P) (expand : RingSplit.ExpansionBound P) (h : CoreLeaves P n) :
    ChargeScale P ∧ LabelAlgebra P ∧ ChargeSpin P ∧ ChargeAction P ∧ ChiralLabels P ∧ CurrentVariations P ∧ Reflection P ∧ PowerDecay P ∧ LogLower P := by
  have mir := mirrorNames_of_list l c chosen ad re named h.mirror
  have cons := currentConserved_of_ward l c chosen words ward h.stress
  obtain ⟨ch, cv, rf⟩ := multiplet_of_half l c chosen words odd cons ward real named h.dims h.half mir h.supplied
  have sv := starVariation l c chosen words odd cons ward real (currentStar_of_mirror mir)
  have spin : CurrentSpin P := fun s e => currentSpin_mirror (mir s e) (fun A C V => by
    have B := built l c chosen s
    obtain ⟨V, rfl⟩ := B.onto V
    rw [B.rot, B.star, B.star, B.rot]
    exact (null_iff B _ _).1 ((l.rot s).star_rot (conjM C) (conjM A) A C (by ext; simp [conjM]) (by ext; simp [conjM]) V)) (h.spin s e)
  have sp := chargeSpin_of_ward l c chosen words ward spin
  have square : RSquare P := fun s e => square_mirror (mir s e) (sp s e) (sv s e) (ch s e).R_vector (square_of_half (sp s e) (ch s e).R_vector (h.square s e))
  have la := labelAlgebra_of_ward l c chosen words ward h.stress spin square ch cv
  have ca : ChargeAction P := by
    intro s e0
    have B := built l c chosen s
    have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
      obtain ⟨V, rfl⟩ := B.onto V
      rw [B.star, B.star]; exact (null_iff B _ _).1 ((l.refl s).star_star V)
    have ps := par_star_of_built (l.rot s) B
    have t (α) := totalAtRealTime tc l c chosen words odd cons ward real (currentStar_of_mirror mir) s e0 α
    exact h.supplied.charges s (closed _ B.fields B.relativity (mixtureInjective_of_leaves l c chosen s)
      (fun α V => ⟨Charges.par_δ (sp s e0) α V, Charges.par_δb (sp s e0) α V⟩) (la s e0).mixed (sv s e0)
      fun α w hw => ⟨t α w hw, total_mirror B.fields ss ps (sv s e0 α) (t α) w hw⟩)
  have sc := chargeScale_of_act l c chosen named h.dims sp ca la h.act
  have act := Flow.dilationAct_of_linear dil l c chosen words cons parity sc la sp ch cv expand h.stress
  exact ⟨sc, la, sp, ca, ch, cv, rf, Flow.powerDecay_of_act l c chosen words cons sp ca la ch cv h.act act h.small h.running, logLower_of_running h.running⟩

end LatticeDag.NameList
