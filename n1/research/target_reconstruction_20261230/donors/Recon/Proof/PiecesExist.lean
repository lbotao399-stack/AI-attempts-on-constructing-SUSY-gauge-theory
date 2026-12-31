import Recon.Proof.StripDer

/-! # The node `PiecesExist`: rotations, translations and boosts from the words

All operators are found on the vectors `cls F` of the positive words `F`, which are total. A motion that keeps the times gives a unitary operator by
`RigidGram` and `UnitaryOfGram`. A one-parameter family of motions gives a flow by `LocalGroup`: by `RigidGram` a motion with parameter `a` changes
the scalar product at `(s, t)` to the one at `(s - a, t + a)`. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon

namespace Rig


open Poin Near Late WordSpaceForm

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label}

theorem total (K : Space S o) : Dense (Submodule.span ℂ (Set.range fun F : (PWd (Label := Label)) => K.cls F.1) : Set K.H) := by
  have : Set.range (fun F : (PWd (Label := Label)) => K.cls F.1) = K.cls '' {F | Positive F} := by ext v; simp
  rw [this]; exact K.dense

/-- A motion that keeps the positive words and the reflection gives a unitary operator. -/
theorem exists_unitary (hG : RigidGram Label) (hU : UnitaryOfGram) (ax : Axioms S G o) (K : Space S o) {A B : SL2} {y : E4}
    (hA : A.1 ∈ unitaryGroup (Fin 2) ℂ) (hB : B.1 ∈ unitaryGroup (Fin 2) ℂ) (r : cj B = A ∧ cj A = B ∧ FieldNodes.flip y = y) (m : (PWd (Label := Label)) → (PWd (Label := Label)))
    (hm : ∀ F, Rigid o A B y F.1 (m F).1) (sm : Function.Surjective m) : ∃ U : K.H ≃ₗᵢ[ℂ] K.H, ∀ F : (PWd (Label := Label)), U (K.cls F.1) = K.cls (m F).1 := by
  refine hU K.H (PWd (Label := Label)) (fun F => K.cls F.1) (fun F => K.cls (m F).1) (total K) ?_ fun F L => ?_
  · have : Set.range (fun F : (PWd (Label := Label)) => K.cls (m F).1) = Set.range fun F : (PWd (Label := Label)) => K.cls F.1 := sm.range_comp fun F : (PWd (Label := Label)) => K.cls F.1
    rw [this]; exact total K
  · exact (hG S G o ax K A B y hA hB _ _ _ _ F.2 (m F).2 L.2 (m L).2 (by rw [r.1, r.2.1, r.2.2]; exact hm F) (hm L)).symm

/-! ## A flow from a family of motions -/

theorem reach_eq (W : ℝ → Wd Label) : reach W = Set.ordConnectedComponent {s | Positive (W s)} 0 := rfl

theorem reach_open {W : ℝ → Wd Label} (h : IsOpen {s | Positive (W s)}) : IsOpen (reach W) := by
  rw [reach_eq]
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  rw [Set.ordConnectedComponent_eq ht]
  exact Set.ordConnectedComponent_mem_nhds.mpr (h.mem_nhds (Set.ordConnectedComponent_subset ht))

theorem reach_pos {W : ℝ → Wd Label} {t : ℝ} (h : t ∈ reach W) : Positive (W t) := h t Set.right_mem_uIcc

/-- A smooth one-parameter family of motions, inverted by the reflection, gives a flow. -/
theorem exists_flow (hL : LocalGroup) (hG : RigidGram Label) (hS : OrbitSmooth Label) (ax : Axioms S G o) (K : Space S o) {A B : ℝ → SL2} {y : ℝ → E4}
    (sA : ∀ i j, ContDiff ℝ ∞ fun t => (A t).1 i j) (sB : ∀ i j, ContDiff ℝ ∞ fun t => (B t).1 i j) (sy : ContDiff ℝ ∞ y)
    (u : ∀ t, (A t).1 ∈ unitaryGroup (Fin 2) ℂ ∧ (B t).1 ∈ unitaryGroup (Fin 2) ℂ)
    (r : ∀ t, cj (B t) = A (-t) ∧ cj (A t) = B (-t) ∧ FieldNodes.flip (y t) = y (-t)) (W : Wd Label → ℝ → Wd Label) (W0 : ∀ F, W F 0 = F)
    (hW : ∀ F s a, Rigid o (A a) (B a) (y a) (W F s) (W F (s + a))) :
    ∃ U : Flow K.H, ∀ F, Positive F → DifferentiableOn ℂ (fun z : ℂ => U.u z.re (K.cls (W F z.im))) {z | z.im ∈ reach (W F)} := by
  have h0 (F t) : Rigid o (A t) (B t) (y t) F (W F t) := by simpa only [W0, zero_add] using hW F 0 t
  have main (F) (pF : Positive F) (t : ℝ) (pt : Positive (W F t)) :=
    hS S G o ax K (fun p => A p.1) (fun p => B p.1) (fun p => y p.1) (fun i j => (sA i j).comp contDiff_fst) (fun i j => (sB i j).comp contDiff_fst)
      (sy.comp contDiff_fst) (fun p => u p.1) F (fun p => W F p.1) pF (fun p => h0 F p.1) (t, 0) pt
  have op (F) (pF : Positive F) : IsOpen {s | Positive (W F s)} := isOpen_iff_mem_nhds.mpr fun t pt =>
    ((Continuous.prodMk continuous_id continuous_const).tendsto t : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 t) (𝓝 (t, 0))).eventually
      (main F pF t pt).1
  have sm (F) (pF : Positive F) (t : ℝ) (pt : Positive (W F t)) : ContDiffAt ℝ ∞ (fun s => K.cls (W F s)) t :=
    (main F pF t pt).2.comp t (f := fun s : ℝ => (s, (0 : ℝ))) (contDiff_id.prodMk contDiff_const).contDiffAt
  obtain ⟨U, hU⟩ := hL K.H (PWd (Label := Label)) (fun F => reach (W F.1)) (fun F s => K.cls (W F.1 s))
    (fun F => ⟨reach_open (op _ F.2), by
      change (Set.ordConnectedComponent _ _).OrdConnected; infer_instance, by
      change (0 : ℝ) ∈ Set.ordConnectedComponent _ _
      rw [Set.self_mem_ordConnectedComponent]
      change Positive _
      rw [W0]; exact F.2⟩)
    (by
      have : {x | ∃ F : (PWd (Label := Label)), x = K.cls (W F.1 0)} = Set.range fun F : (PWd (Label := Label)) => K.cls F.1 := by
        ext x; simp only [W0, Set.mem_setOf_eq, Set.mem_range, eq_comm]
      rw [this]; exact total K)
    (fun F L s hs s' hs' t ht t' ht' e => by
      have q := hG S G o ax K (A (t' - t)) (B (t' - t)) (y (t' - t)) (u _).1 (u _).2 (W F.1 s) (W F.1 (s + -(t' - t))) (W L.1 t) (W L.1 (t + (t' -
        t)))
      rw [(r _).1, (r _).2.1, (r _).2.2, show s + -(t' - t) = s' by linarith, show t + (t' - t) = t' by ring] at q
      refine (q (reach_pos hs) (reach_pos hs') (reach_pos ht) (reach_pos ht') ?_ ?_).symm
      · have := hW F.1 s (-(t' - t)); rwa [show s + -(t' - t) = s' by linarith] at this
      · have := hW L.1 t (t' - t); rwa [show t + (t' - t) = t' by ring] at this)
    (fun F s _ t ht => (contDiffAt_const.inner ℂ (sm _ F.2 t (reach_pos ht))).contDiffWithinAt)
  exact ⟨U, fun F pF => hU ⟨F, pF⟩⟩

/-! ## The motions -/

theorem cj_cj (A : SL2) : cj (cj A) = A := by ext i j; exact Complex.conj_conj _

theorem cj_one : cj 1 = 1 := map_one _

theorem flip_zero : FieldNodes.flip 0 = 0 := by simp [FieldNodes.flip]

theorem flip_sp (y : Fin 3 → ℝ) : FieldNodes.flip (sp y) = sp y := by
  rw [FieldNodes.flip, show sp y 0 = 0 from rfl]; simp

/-- A translation of space keeps the times. -/
theorem moved_positive (y : Fin 3 → ℝ) {F : Wd Label} (pF : Positive F) : Positive (shw (sp y) F) :=
  ⟨shw_ordered pF.1, fun p hp x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have := pF.2 r hr _ (sh_support hx)
    rwa [PiLp.sub_apply, show sp y 0 = 0 from rfl, sub_zero] at this⟩

theorem Ct_exp (t : ℝ) : (Ct t).1 = !![Complex.exp (t * I / 2), 0; 0, Complex.exp (-(t * I / 2))] := by
  change boost 2 _ = _
  rw [Plane.boost2, Complex.cosh_add_sinh, Complex.cosh_sub_sinh]

theorem Ct_sym (t : ℝ) : Ct' t = Ct t := Subtype.ext (by
  change (Ct t).1ᵀ = _
  rw [Ct_exp]; ext i j; fin_cases i <;> fin_cases j <;> rfl)

theorem Ct_add (s t : ℝ) : Ct t * Ct s = Ct (s + t) := Subtype.ext (by
  rw [Matrix.SpecialLinearGroup.coe_mul, Ct_exp, Ct_exp, Ct_exp, Matrix.mul_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_add]
  rw [← neg_add, show (t : ℂ) * I / 2 + s * I / 2 = ((s + t : ℝ) : ℂ) * I / 2 by push_cast; ring])

theorem Ct_cj (t : ℝ) : cj (Ct t) = Ct (-t) := Subtype.ext (by
  have e : conj ((t : ℂ) * I / 2) = -(t * I / 2) := by rw [map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]; ring
  have n : ((-t : ℝ) : ℂ) * I / 2 = -(t * I / 2) := by push_cast; ring
  change (Ct t).1.map conj = _
  rw [Ct_exp, Ct_exp, n, neg_neg]
  ext i j
  fin_cases i <;> fin_cases j
  · exact (Complex.exp_conj _).symm.trans (congrArg _ e)
  · exact map_zero (starRingEnd ℂ)
  · exact map_zero (starRingEnd ℂ)
  · exact (Complex.exp_conj _).symm.trans (congrArg _ (by rw [map_neg, e, neg_neg])))

theorem shw_add (o : Ops Label) (y z : E4) (F : Wd Label) : shw z (shw y F) = shw (y + z) F :=
  Late.moved_eq (to_moved (o := o) (then_moved (of_moved (shw_moved y F)) (shw_moved z _)))

/-- The word turned in the plane `(x₀, x₃)`. -/
def bw (o : Ops Label) (F : Wd Label) (t : ℝ) : Wd Label := (exists_turned o (Ct t) (Ct' t) (mem_Ct t) (mem_Ct' t) F).choose

theorem bw_turned (o : Ops Label) (F : Wd Label) (t : ℝ) : Turned o (Ct t) (Ct' t) F (bw o F t) := (exists_turned o _ _ (mem_Ct t) (mem_Ct' t) F).choose_spec

theorem bw_add (o : Ops Label) (F : Wd Label) (s a : ℝ) : Turned o (Ct a) (Ct' a) (bw o F s) (bw o F (s + a)) := by
  have c := turned_comp (mem_Ct s) (mem_Ct' s) (bw_turned o F s) (bw_turned o (bw o F s) a)
  have e : Ct' a * Ct' s = Ct' (s + a) := by rw [Ct_sym, Ct_sym, Ct_sym, Ct_add]
  rw [Ct_add, e] at c
  rw [turned_unique (mem_Ct _) (mem_Ct' _) (bw_turned o F (s + a)) c]
  exact bw_turned o _ a

/-! ## The four pieces -/

variable (hU : UnitaryOfGram) (hG : RigidGram Label) (hS : OrbitSmooth Label) (hL : LocalGroup) (ax : Axioms S G o) (K : Space S o)

include hG ax

include hU in
/-- Rotations of space. -/
theorem exists_rot (A : SL2) : ∃ U : K.H ≃ₗᵢ[ℂ] K.H,
    A.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ F F', Positive F → Turned o A (cj A) F F' → U (K.cls F) = K.cls F' := by
  by_cases hA : A.1 ∈ unitaryGroup (Fin 2) ℂ
  · choose m hm using exists_turned o A (cj A) hA (mem_cj hA)
    obtain ⟨-, hA'⟩ := mem_inv hA
    obtain ⟨U, e⟩ := exists_unitary hG hU ax K hA (mem_cj hA) ⟨cj_cj A, rfl, flip_zero⟩ (fun F => ⟨m F.1, turned_positive hA (hm _) F.2⟩)
      (fun F => of_turned (hm _)) fun F => by
        obtain ⟨F0, h⟩ := exists_turned o A⁻¹ (cj A⁻¹) hA' (mem_cj hA') F.1
        refine ⟨⟨F0, turned_positive hA' h F.2⟩, Subtype.ext (Rig.trivial (o := o) ?_)⟩
        have c := turned_comp hA' (mem_cj hA') h (hm F0)
        rw [mul_inv_cancel, show cj A * cj A⁻¹ = 1 by rw [cj, cj, ← map_mul, mul_inv_cancel, map_one]] at c
        exact of_turned c
    exact ⟨U, fun _ F F' pF t => by rw [e ⟨F, pF⟩, turned_unique hA (mem_cj hA) t (hm F)]⟩
  · exact ⟨.refl ℂ _, fun h => absurd h hA⟩

include hU in
/-- Translations of space. -/
theorem exists_space (y : Fin 3 → ℝ) : ∃ U : K.H ≃ₗᵢ[ℂ] K.H, ∀ F F', Positive F → Moved (sp y) F F' → U (K.cls F) = K.cls F' := by
  have n : sp (-y) = -sp y := by ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [sp]
  obtain ⟨U, e⟩ := exists_unitary hG hU ax K (A := 1) (B := 1) (y := sp y) one_mem one_mem ⟨cj_one, cj_one, flip_sp y⟩
    (fun F => ⟨shw (sp y) F.1, moved_positive y F.2⟩) (fun F => of_moved (shw_moved _ _)) fun F =>
      ⟨⟨shw (-sp y) F.1, n ▸ moved_positive (-y) F.2⟩, Subtype.ext (Late.moved_eq (shw_back _ _)).symm⟩
  exact ⟨U, fun F F' pF m => by rw [e ⟨F, pF⟩, Late.moved_eq m]⟩

include hS hL in
/-- Translations in time. -/
theorem exists_time : ∃ T : Flow K.H, ∀ F, Positive F →
    DifferentiableOn ℂ (fun z : ℂ => T.u z.re (K.cls (shw (z.im • e0) F))) {z | z.im ∈ reach fun t => shw (t • e0) F} :=
  exists_flow hL hG hS ax K (A := fun _ => 1) (B := fun _ => 1) (y := fun t => t • e0) (fun _ _ => contDiff_const)
    (fun _ _ => contDiff_const) (contDiff_id.smul contDiff_const) (fun _ => ⟨one_mem, one_mem⟩)
    (fun t => ⟨cj_one, cj_one, (flip_time t).trans (neg_smul _ _).symm⟩) (fun F t => shw (t • e0) F)
    (fun F => Rig.trivial (o := o) (by
      have := of_moved (o := o) (shw_moved ((0 : ℝ) • e0) F)
      rw [zero_smul] at this
      simpa only [zero_smul] using this))
    fun F s a => of_moved (by
      change Moved (a • e0) (shw (s • e0) F) (shw ((s + a) • e0) F)
      rw [add_smul, ← shw_add o]; exact shw_moved _ _)

include hS hL in
/-- Boosts. -/
theorem exists_boost : ∃ B : Flow K.H, ∀ F (Ft : ℝ → Wd Label), Positive F → (∀ t, Turned o (Ct t) (Ct' t) F (Ft t)) →
    DifferentiableOn ℂ (fun z : ℂ => B.u z.re (K.cls (Ft z.im))) {z | z.im ∈ reach Ft} := by
  have s1 (i j) : ContDiff ℝ ∞ fun t => (Ct t).1 i j :=
    ContDiff.comp (f := fun t : ℝ => (t, (0 : ℝ))) (Ct_smooth i j) (contDiff_id.prodMk contDiff_const)
  have s2 (i j) : ContDiff ℝ ∞ fun t => (Ct' t).1 i j := s1 j i
  have r (t : ℝ) : cj (Ct' t) = Ct (-t) ∧ cj (Ct t) = Ct' (-t) ∧ FieldNodes.flip 0 = 0 := by
    rw [Ct_sym, Ct_sym]; exact ⟨Ct_cj t, Ct_cj t, flip_zero⟩
  obtain ⟨B, hB⟩ := exists_flow hL hG hS ax K (A := Ct) (B := Ct') (y := fun _ => 0) s1 s2 contDiff_const
    (fun t => ⟨mem_Ct t, mem_Ct' t⟩) r (bw o) (fun F => turned_zero (bw_turned o F 0)) fun F s a => of_turned (bw_add o F s a)
  refine ⟨B, fun F Ft pF t => ?_⟩
  obtain rfl : Ft = bw o F := funext fun s => turned_unique (mem_Ct s) (mem_Ct' s) (t s) (bw_turned o F s)
  exact hB F pF

end Rig

open Poin Rig Near Late

/-- **The node `PiecesExist`, from its parts.** -/
theorem piecesExist_of (hL : LocalGroup) (hU : UnitaryOfGram) (hG : RigidGram Label) (hS : OrbitSmooth Label) : PiecesExist Label := by
  intro S G o ax K
  choose R hR using exists_rot hU hG ax K
  choose Y hY using exists_space hU hG ax K
  obtain ⟨T, hT⟩ := exists_time hG hS hL ax K
  obtain ⟨B, hB⟩ := exists_boost hG hS hL ax K
  exact ⟨{
    R := R, Y := Y, T := T, B := B
    rot := fun A F F' hA pF t => hR A hA F F' pF t
    space := fun y F F' pF m => hY y F F' pF m
    time := fun F Ft pF m => by
      obtain rfl : Ft = fun t => shw (t • e0) F := funext fun t => Late.moved_eq (m t)
      exact hT F pF
    boosts := fun C C' F Ft hC pF t => by
      obtain rfl : C = Ct := funext fun t => Subtype.ext (hC t).1
      obtain rfl : C' = Ct' := funext fun t => Subtype.ext (hC t).2
      exact hB F Ft pF t }⟩

end Recon
