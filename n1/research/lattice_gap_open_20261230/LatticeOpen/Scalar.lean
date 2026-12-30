import LatticeOpen.Massless
import LatticeMove.Reflected
import LatticeMove.Grid

/-!
# The scalar of the notes from constant coefficients

`OneMap.Renorm` asks five things of the scalar `D.z` that the notes subtract. The notes average their scalar over the translations by one coarse cell (OA Schedule translations §2, the average `P_N`). After that a scalar
has the same coefficients at all sites: `D.z i N V f = a⁴ Σ_x Σ_γ k_γ ∂^γ f(x)`. For such a scalar four of the five clauses are theorems, with two rules for the numbers `k`:
they are 0 for odd labels, and a reflection of the label gives the conjugate numbers with the sign of `γ`. The fifth clause, `ScalarCentred`, stays a hypothesis.

`final_of_open_averaged` and `final_of_massless_averaged` are the two root theorems with `AveragedRenorm` in place of `Renorm`. The open leaves are the same.
-/

noncomputable section

open XuGap.ActualFiniteSU2OverlapU01 Filter Topology GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeMove

namespace LatticeOpen

section
variable {tr : Trajectory}

/-- The scalar with coefficients `k`: `a⁴ Σ_x Σ_γ k_γ ∂^γ f(x)`, the sum over all sites. The coefficients are the same at all sites. -/
def num (tr : Trajectory) (i N : ℕ) (k : List (Fin 4) →₀ ℂ) (f : Test) : ℂ :=
  ∑ x, (tr.a N ^ 4 : ℂ) * k.sum fun γ c => profile γ f (tr.pos i N x) * c

theorem num_linear (i N : ℕ) (k) : IsLinearMap ℂ (num tr i N k) where
  map_add f g := by
    simp only [num, Compact.profile_add, SchwartzMap.add_apply, add_mul, Finsupp.sum_add, mul_add, Finset.sum_add_distrib]
  map_smul c f := by
    simp only [num, Compact.profile_smul, SchwartzMap.smul_apply, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun γ _ => by ring

/-- A sum over the lattice does not see a translation by a lattice vector. -/
theorem num_translate (i N : ℕ) (k) (d : Fin 4 → ℤ) {f g : Test} (h : ∀ x, g x = f (x - latticeVec tr N d)) (hf : InBox tr i f) (hg : InBox tr i g) :
    num tr i N k g = num tr i N k f := by
  set τ : Move (tr.size i N) := translate d
  have supp : ∀ x, x ∈ tsupport f → x + latticeVec tr N d ∈ tsupport g := by
    have : tsupport f ⊆ (fun x => x + latticeVec tr N d) ⁻¹' tsupport g :=
      closure_minimal (fun x hx => subset_tsupport _ (by
        rw [Function.mem_support, h, add_sub_cancel_right]; exact hx)) ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun x hx => this hx
  have supp' : ∀ x, x ∈ tsupport g → x - latticeVec tr N d ∈ tsupport f := by
    have : tsupport g ⊆ (fun x => x - latticeVec tr N d) ⁻¹' tsupport f :=
      closure_minimal (fun x hx => subset_tsupport _ (by
        rw [Function.mem_support, h] at hx; exact hx)) ((isClosed_tsupport _).preimage (by fun_prop))
    exact fun x hx => this hx
  unfold num
  rw [← Equiv.sum_comp τ.site]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  change profile γ g (tr.pos i N (τ.site x)) * k γ = profile γ f (tr.pos i N x) * k γ
  congr 1
  by_cases hx : ∀ μ, 0 ≤ ((coord x μ).val : ℤ) + d μ ∧ ((coord x μ).val : ℤ) + d μ < tr.size i N
  · obtain ⟨hs, hc⟩ := translate_inner hx
    have hp : tr.pos i N (τ.site x) - latticeVec tr N d = tr.pos i N x := by
      ext μ
      change tr.pos i N (τ.site x) μ - latticeVec tr N d μ = _
      rw [pos_apply, pos_apply, vec_apply]
      have : ((coord (τ.site x) (μ - 1)).val : ℝ) = (coord x (μ - 1)).val + d (μ - 1) := by exact_mod_cast hc (μ - 1)
      rw [this]; ring
    rw [profile_shift h, hp]
  · have h1 : tr.pos i N x ∉ tsupport f := fun q => hx fun μ => by
      have b := hg _ (supp _ q) (μ + 1)
      have e : (tr.pos i N x + latticeVec tr N d) (μ + 1) =
          tr.a N * (((((coord x μ).val : ℤ) + d μ : ℤ) : ℝ) - (tr.size i N : ℝ) / 2) := by
        change tr.pos i N x (μ + 1) + latticeVec tr N d (μ + 1) = _
        rw [pos_apply, vec_apply, add_sub_cancel_right]; push_cast; ring
      rw [e] at b
      exact coord_in b
    have h2 : tr.pos i N (τ.site x) ∉ tsupport g := fun q => hx fun μ => by
      have b := hf _ (supp' _ q) (μ + 1)
      have e : (tr.pos i N (τ.site x) - latticeVec tr N d) (μ + 1) =
          tr.a N * (((((coord (τ.site x) μ).val : ℤ) - d μ : ℤ) : ℝ) - (tr.size i N : ℝ) / 2) := by
        change tr.pos i N (τ.site x) (μ + 1) - latticeVec tr N d (μ + 1) = _
        rw [pos_apply, vec_apply, add_sub_cancel_right]; push_cast; ring
      rw [e] at b
      have b' := coord_in b
      have c : ((coord (τ.site x) μ).val : ℤ) = (coord x μ).val + d μ - tr.size i N * wraps _ (d μ) (coord x μ) := by
        change ((coord (shiftSite d x) μ).val : ℤ) = _
        rw [coord_shift, add_cls]
      have l := (coord x μ).isLt
      have l' := (coord (τ.site x) μ).isLt
      have w : wraps (tr.size i N) (d μ) (coord x μ) = 0 := by
        have hn : (0 : ℤ) < tr.size i N := by omega
        by_contra q0
        rcases lt_or_gt_of_ne q0 with q1 | q1
        · nlinarith [mul_le_mul_of_nonneg_left (by omega : wraps (tr.size i N) (d μ) (coord x μ) ≤ -1) hn.le]
        · nlinarith [mul_le_mul_of_nonneg_left (by omega : 1 ≤ wraps (tr.size i N) (d μ) (coord x μ)) hn.le]
      rw [w] at c
      omega
    rw [profile_zero h1, profile_zero h2]

/-- The reflection rule for the coefficients gives the reflected number, on each lattice. -/
theorem num_refl (i N : ℕ) (μ : Fin 4) {k k' : List (Fin 4) →₀ ℂ} (hk : ∀ γ, k' γ = sign μ γ * star (k γ)) {f g : Test} (h : ∀ x, g x = star (f (flipL (μ + 1) x))) (hf : InBox tr i f) :
    num tr i N k' g = star (num tr i N k f) := by
  have hg : InBox tr i g := inBox_flip h hf
  have hs : k'.support ⊆ k.support := fun γ hγ => by
    rw [Finsupp.mem_support_iff] at hγ ⊢
    intro q; apply hγ; rw [hk, q, star_zero, mul_zero]
  unfold num
  rw [star_sum, ← Equiv.sum_comp (rsiteE μ) fun x => star ((tr.a N ^ 4 : ℂ) * k.sum fun γ c => profile γ f (tr.pos i N x) * c)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have c : star (tr.a N ^ 4 : ℂ) = (tr.a N ^ 4 : ℂ) := by rw [star_pow]; exact congrArg (· ^ 4) (Complex.conj_ofReal _)
  rw [star_mul', c]
  congr 1
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp), Finsupp.sum, star_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  change _ = star (profile γ f (tr.pos i N (rsite μ x)) * k γ)
  rw [star_mul', hk]
  by_cases hx : (coord x μ).val = 0
  · have hx' : (coord (rsite μ x) μ).val = 0 := by rw [coord_rsite, if_pos rfl, neg_val_zero]; exact hx
    rw [profile_zero (outside hx hg), profile_zero (outside hx' hf)]; simp
  · rw [profile_flip h, pos_rsite i N μ hx]
    linear_combination (star (profile γ f (flipL (μ + 1) (tr.pos i N x))) * star (k γ)) * Symmetry.sign_sq μ γ


end

/-! ## The clauses of `Renorm` -/

/-- **`Renorm` with the scalar given by coefficients.** `k i N V` are the numbers of the averaged scalar, one for each derivative `γ` of the test function.

The two rules `odd` and `mirror` say what the clauses `Renorm.scalar` and `ScalarReflection` need. Alone they can always be satisfied (`k = 0`). But the leaves, `contactZero` among them, and `centred` are meant for the SAME `k`,
the coefficients of the notes. For these the two rules are proved on paper (OA Schedule products §4, OA Schedule translations §4 with OA Schedule reflection (13), (14)), not in Lean.

Linearity in the test function and the invariance under translations by `a₀ ℤ⁴` need no rule: the coefficients do not depend on the site, and `a₀` is a multiple of the spacing for the lattices of
`Energy.Lattices` (`ExplicitLattice.grid`). -/
structure AveragedRenorm {P : Programme} (X : Xi.Auxiliary P) (D : BoundsSplit.Notes P.tr) (k : ℕ → ℕ → Label → List (Fin 4) →₀ ℂ) : Prop where
  fields : OneMap.Covariant P.R
  notes : OneMap.Covariant D.R
  atZero : X.R0.ren = D.R.ren
  generators : D.G = OneMap.homogeneous
  reflection : ∀ μ V, D.θ μ V = lrefl (μ - 1) V
  /-- What the scalar is. -/
  scalar : ∀ i N V f, D.z i N V f = num (massless P.tr) i N (k i N V) f
  odd : ∀ V, lpar V = -V → ∀ i N, k i N V = 0
  mirror : ∀ μ i N V γ, k i N (lrefl μ V) γ = sign μ γ * star (k i N V γ)
  /-- The analytic clause: the scalar is near the mean value of the field. -/
  centred : ScalarCentred D
  plus : OneMap.PlusClause X

/-- **The four algebraic clauses.** `sites` is the clause `Grid.sites`. -/
theorem AveragedRenorm.renorm {P : Programme} {X : Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr} {k} (h : AveragedRenorm X D k)
    (sites : ∀ᶠ N in atTop, ∃ q : ℕ, D.a₀ = q * P.tr.a N) : OneMap.Renorm X D where
  fields := h.fields
  notes := h.notes
  atZero := h.atZero
  generators := h.generators
  reflection := h.reflection
  scalar V e i N f := by rw [h.scalar, h.odd V e]; simp [num]
  linear i N V := by rw [show D.z i N V = num (massless P.tr) i N (k i N V) from funext (h.scalar i N V)]; exact num_linear i N _
  shift :=
    { translation := by
        refine Eventually.of_forall fun i V _ δ q hδ => ?_
        filter_upwards [sites] with N ⟨m, hm⟩ f a b
        rw [h.scalar, h.scalar]
        exact num_translate (tr := massless P.tr) i N (k i N V) (fun μ => m * q (μ + 1)) (fun x => by rw [← gridVec_eq D hm q]; rfl)
          (inBox_of_inside hδ a (List.mem_singleton_self _)) (inBox_of_inside hδ b (List.mem_singleton_self _))
      reflection := by
        refine Eventually.of_forall fun i V _ μ δ f hδ hin => tendsto_const_nhds.congr fun N => ?_
        have e := num_refl (tr := massless P.tr) i N (μ - 1) (h.mirror (μ - 1) i N V) (f := f) (g := reflT μ f) (fun x => by rw [sub_add_cancel]; rfl)
          (inBox_of_inside hδ hin (List.mem_singleton_self _))
        rw [h.scalar, h.scalar, h.reflection, e, sub_self]
      centred := h.centred }
  plus := h.plus

/-! ## The root theorems -/

/-- **`final_of_open` with the averaged scalar.** The open leaves are the same 33. Of the clauses of `Renorm` about the scalar only `centred` is left, and the two rules for `k` come in. -/
theorem final_of_open_averaged {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Recon.ScalarEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ OpenLeaves P op D X n o) : Final := by
  refine final_of_open lat hK S h0 hI form est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨k, r⟩, li, q, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r.renorm (ex.grid a).sites, li, q, h⟩

/-- **`final_of_massless` with the averaged scalar.** The open leaves are the same 32.

The weaker forms of three leaves and the strictly positive masses go with it: `(est.strong form h0)` in place of `est`, and `PositiveMass.strict_final.mp`. -/
theorem final_of_massless_averaged {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Recon.ScalarEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ MasslessLeaves P op D X n o) : Final := by
  refine final_of_massless lat hK S h0 hI form est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨k, r⟩, li, q, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r.renorm (ex.grid a).sites, li, q, m, h⟩

end LatticeOpen

/-! Checked at compile time: with `Renorm X D` in place of `∃ k, AveragedRenorm X D k` the two statements are those of `final_of_open` and `final_of_massless`. -/

open Lean Elab Command in
run_cmd do
  for (new, old) in [(``LatticeOpen.final_of_open_averaged, ``LatticeOpen.final_of_open), (``LatticeOpen.final_of_massless_averaged, ``LatticeOpen.final_of_massless)] do
    let t := (← getConstInfo new).type
    let s := t.replace fun e =>
      if e.isAppOfArity ``Exists 2 then
        match e.appArg! with
        | .lam _ _ (.app b (.bvar 0)) _ =>
          if b.isAppOfArity ``LatticeOpen.AveragedRenorm 3 && !b.hasLooseBVar 0 then some (mkAppN (mkConst ``LatticeDag.OneMap.Renorm) (b.getAppArgs.map (·.lowerLooseBVars 1 1))) else none
        | _ => none
      else none
    unless t != s && s == (← getConstInfo old).type do throwError "{new} differs from {old} in more than the scalar"
