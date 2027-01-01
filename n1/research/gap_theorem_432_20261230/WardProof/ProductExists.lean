import GoT.Proof.AxialReal
import WardDag.Dictionary
import WardDag.LabelProjection
import WardDag.MeanCoefficient
import WardDag.MeanRing
import WardDag.ProductExists
import WardDag.StarDescent
import WardDag.StarRing
import WardLib.LabRot
import WardLib.ModelPoint

open Complex Matrix Filter Topology MeasureTheory

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace GoT.WardProof

namespace ProductExists

open Ward GoT.WardLib.LabRot GoT.WardLib.ModelPoint

open GoT.WardLib.ModelLorentz (cA)

variable {T : Theory}

/-! ### Static labels -/

theorem lab_static (SF : Stmt.StaticField) (h : Core T) {V : T.L} (s : T.Static V) : ∃ c, lab T V (-c) = 0 := by
  obtain ⟨c, hc⟩ := SF T h V s
  exact ⟨c, lab_eq_zero.mpr fun f => by rw [hc, neg_neg]⟩

theorem lab_inj (h : Core T) {V : T.L} (e : lab T V 0 = 0) : V = 0 :=
  h.field_injective V fun f _ => by rw [lab_eq_zero.mp e]; simp

theorem static_par (SF : Stmt.StaticField) (h : Core T) {V : T.L} (s : T.Static V) : T.par V = V := by
  obtain ⟨c, hc⟩ := lab_static SF h s
  have k := congrArg (WardLib.ModelLorentz.act h (-1)) hc
  rw [WardLib.ModelLorentz.act_lab, map_zero] at k
  have m : cA (-1) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [WardLib.ModelLorentz.cA]
  rw [m] at k
  have := congrArg₂ (· - ·) k hc
  simp only [lab_sub, sub_self] at this
  exact sub_eq_zero.mp (lab_inj h this)

theorem scalar_moves (SF : Stmt.StaticField) (h : Core T) : ¬ T.Static T.φb := fun s => by
  obtain ⟨c, hc⟩ := SF T h _ s
  have l (α) : T.lamb α = 0 := h.field_injective _ fun f _ => by
    rw [Theory.lamb, ← (h.variation α _ f).2, show T.par T.φb = T.φb from (h.φ_scalar _).2, hc]
    simp
  exact h.Fb_ne (by simp [Theory.Fb, l])

/-! ### The space of the scalar and the descendant -/

def core (T : Theory) : Submodule ℂ T.L :=
  Submodule.span ℂ {T.φb} ⊔ Submodule.span ℂ {V | ∃ g μ, V = T.rot g (T.abar μ)}

theorem par_rot (g) (V : T.L) : T.par (T.rot g V) = T.rot g (T.par V) := by
  have : ((-1, -1) : SL2 × SL2) * g = g * (-1, -1) := by ext <;> simp
  change (T.rot (-1, -1) * T.rot g) V = (T.rot g * T.rot (-1, -1)) V
  rw [← map_mul, ← map_mul, this]

theorem core_dim (h : Core T) (ha : ∀ μ, T.abar μ ∈ T.dim 7) : core T ≤ T.dim 7 := by
  refine sup_le ?_ ?_ <;> rw [Submodule.span_le]
  · rintro _ rfl; exact h.dim_mono (by norm_num) h.φ_dim.2
  · rintro _ ⟨g, μ, rfl⟩; exact h.rot_dim _ _ _ (ha μ)

theorem core_rot (h : Core T) (g) : ∀ V ∈ core T, T.rot g V ∈ core T := by
  change core T ≤ (core T).comap (T.rot g)
  refine sup_le ?_ ?_ <;> rw [Submodule.span_le]
  · rintro _ rfl
    change T.rot g T.φb ∈ core T
    rw [(h.φ_scalar g).2]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · rintro _ ⟨g', μ, rfl⟩
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨g * g', μ, ?_⟩)
    rw [map_mul]; rfl

theorem core_static (SF : Stmt.StaticField) (h : Core T) (ha : ∀ μ, T.par (T.abar μ) = -T.abar μ) :
    ∀ V ∈ core T, T.Static V → V = 0 := by
  intro V hV s
  obtain ⟨x, hx, o, ho, rfl⟩ := Submodule.mem_sup.mp hV
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have po : T.par o = -o := by
    have : Submodule.span ℂ {V | ∃ g μ, V = T.rot g (T.abar μ)} ≤ LinearMap.ker (T.par + 1) := by
      rw [Submodule.span_le]; rintro _ ⟨g, μ, rfl⟩
      change T.par (T.rot g (T.abar μ)) + T.rot g (T.abar μ) = 0
      rw [par_rot, ha, map_neg, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left (this ho)
  have k := static_par SF h s
  rw [map_add, map_smul, show T.par T.φb = T.φb from (h.φ_scalar _).2, po, add_right_inj] at k
  have o0 : o = 0 := by
    have : (2 : ℂ) • o = 0 := by rw [two_smul]; nth_rewrite 1 [← k]; exact neg_add_cancel o
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  subst o0
  rw [add_zero] at s ⊢
  by_cases a0 : a = 0
  · rw [a0, zero_smul]
  · refine absurd (fun μ => ?_) (scalar_moves SF h)
    have := s μ
    rw [map_smul] at this
    exact (smul_eq_zero.mp this).resolve_left a0

/-! ### Words and finite parts -/

theorem finite_part (L : XuGap.FinitePart) (S : Submodule ℂ T.L) [FiniteDimensional ℂ S] (Y : ℝ → T.L)
    (hY : ∀ t, Y t ∈ S) : ∃ Y' : T.L, ∀ ℓ : T.L →ₗ[ℂ] ℂ, L.value (fun t => ℓ (Y t)) = ℓ Y' := by
  let b := Module.finBasis ℂ S
  refine ⟨∑ i, L.value (fun t => b.repr ⟨Y t, hY t⟩ i) • (b i : T.L), fun ℓ => ?_⟩
  have e (t) : Y t = ∑ i, b.repr ⟨Y t, hY t⟩ i • (b i : T.L) := by
    have := congrArg Subtype.val (b.sum_repr ⟨Y t, hY t⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using this.symm
  have : (fun t => ℓ (Y t)) = ∑ i, ℓ (b i) • fun t => b.repr ⟨Y t, hY t⟩ i := by
    funext t; rw [e t]; simp [mul_comm]
  rw [this, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem exists_word (S : Submodule ℂ T.L) [FiniteDimensional ℂ S] (D : ℝ → T.L) (hD : ∀ t, D t ∈ S) (c : ℝ → ℂ) :
    ∃ Φ : XuGap.AngularWord (probes (Lab T)) Unit, ∀ t, Φ.localSum () t = lab T (D t) (c t) := by
  let b := Module.finBasis ℂ S
  let C : Fin (Module.finrank ℂ S + 1) → ℝ → ℂ := Fin.cons c fun i t => b.repr ⟨D t, hD t⟩ i
  let f : Fin (Module.finrank ℂ S + 1) → Lab T := Fin.cons (lab T 0 1) fun i => inl T (b i)
  have e (t) : ∑ k, C k t • f k = lab T (D t) (c t) := by
    have := congrArg (fun x : S => inl T x.1) (b.sum_repr ⟨D t, hD t⟩)
    rw [Fin.sum_univ_succ, lab_split, add_comm]
    refine congrArg₂ (· + ·) (Eq.trans ?_ this) rfl
    simp only [C, f, Fin.cons_succ, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
  refine ⟨⟨_, C, fun _ => f, fun _ i t => (probes (Lab T)).eval i (∑ k, C k t • f k), fun _ i => ?_⟩, e⟩
  simp only [map_sum, map_smul, sub_self]
  exact tendsto_const_nhds

/-- A functional on upstream's labels is a probe. -/
def probe (ℓ : Lab T →ₗ[ℂ] ℂ) : T.Probe where
  lam := ℓ (lab T 0 1)
  ev := ℓ ∘ₗ inl T
  unit V c hc := by
    have : lab T V (-c) = 0 := lab_eq_zero.mpr fun f => by rw [hc, neg_neg]
    rw [lab_split] at this
    have k := congrArg ℓ this
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at k
    change ℓ (inl T V) = _
    linear_combination k

theorem probe_on (ℓ : Lab T →ₗ[ℂ] ℂ) (z V) : (probe ℓ).on z V = ℓ (lab T V z) := by
  rw [lab_split, map_add, map_smul, smul_eq_mul, Theory.Probe.on, add_comm, mul_comm]; rfl

theorem small_limit {z : ℝ → ℂ} {Z : ℝ → T.L} (e : T.Small (fun s _ => z s) fun s _ => Z s) (ℓ : Lab T →ₗ[ℂ] ℂ) :
    Tendsto (fun t => ℓ (lab T (Z (Real.exp (-t))) (z (Real.exp (-t))))) atTop (𝓝 0) := by
  obtain ⟨C, δ, r, d0, r0, H⟩ := e (probe ℓ)
  have a : Tendsto (fun t => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have b : Tendsto (fun t => C * Real.exp (-t) ^ δ) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 δ (Or.inr d0.le)).tendsto.comp a).const_mul C
    rwa [Real.zero_rpow d0.ne', mul_zero] at this
  refine squeeze_zero_norm' ?_ b
  filter_upwards [a.eventually (ge_mem_nhds r0)] with t ht
  rw [← probe_on]
  exact H _ (Real.exp_pos _) ht (EuclideanSpace.single 0 1) (by simp)

/-! ### The coefficient map -/

/-- `V ↦ D(pV, φb) + D(φb, pV)` with its number. -/
def mapL (p : Module.End ℂ T.L) (c : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ) (D : T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L) : T.L →ₗ[ℂ] Lab T :=
  (Submodule.mkQ _).comp (((D.flip T.φb + D T.φb).prod (c.flip T.φb + c T.φb)).comp p)

theorem mapL_apply (p : Module.End ℂ T.L) (c D V) :
    mapL p c D V = lab T (D (p V) T.φb + D T.φb (p V)) (c (p V) T.φb + c T.φb (p V)) := rfl

def coef (h : Core T) (p : Module.End ℂ T.L) (p0 : ∀ V, T.Static V → p V = 0) (c : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ)
    (D : T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L) : Module.End ℂ (Lab T) :=
  Submodule.liftQ _ ((mapL p c D).comp (LinearMap.fst ℂ T.L ℂ)) fun x hx => by
    have s := static_of h ((Submodule.Quotient.mk_eq_zero _).mpr hx : lab T x.1 x.2 = 0)
    change mapL p c D x.1 = 0
    rw [mapL_apply, p0 _ s]; simp only [map_zero, LinearMap.zero_apply, add_zero]; rfl

theorem coef_lab (h : Core T) (p : Module.End ℂ T.L) (p0) (c D V z) : coef h p p0 c D (lab T V z) =
    lab T (D (p V) T.φb + D T.φb (p V)) (c (p V) T.φb + c T.φb (p V)) := rfl

theorem coef_rot (h : Core T) {p : Module.End ℂ T.L} {p0} {c : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ} {D : T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L}
    (pr : ∀ g V, p (T.rot g V) = T.rot g (p V)) (cc : ∀ g V W, c (T.rot g V) (T.rot g W) = c V W)
    (cD : ∀ g V W, D (T.rot g V) (T.rot g W) = T.rot g (D V W)) (g V z) :
    coef h p p0 c D (lab T (T.rot g V) z) =
      lab T (T.rot g (D (p V) T.φb + D T.φb (p V))) (c (p V) T.φb + c T.φb (p V)) := by
  have a1 := cc g (p V) T.φb; have a2 := cc g T.φb (p V)
  have b1 := cD g (p V) T.φb; have b2 := cD g T.φb (p V)
  rw [(h.φ_scalar g).2] at a1 a2 b1 b2
  rw [coef_lab, pr, a1, a2, b1, b2, map_add]

end ProductExists

open Ward ProductExists GoT.WardLib.LabRot GoT.WardLib.ModelPoint

/-- **T8.** -/
theorem ProductExists (SF : Stmt.StaticField) (_ : Stmt.VacuumValue) (SR : Ward.StarRing) (MC : Ward.MeanCoefficient)
    (MR : Ward.MeanRing) (SD : Ward.StarDescent) (Dc : Ward.Dictionary) (LP : Ward.LabelProjection) :
    Ward.ProductExists := by
  intro T h M Fr Hk
  obtain ⟨-, v, v0, cv, -⟩ := SR T h
  obtain ⟨S⟩ := h.expansion
  obtain ⟨c, D, mean, hD, -⟩ := MC T h 10 10 S
  obtain ⟨-, H⟩ := MR T h v cv
  obtain ⟨Y, hY, hs⟩ := H 10 10 S c D le_rfl le_rfl mean
  obtain ⟨ab, -⟩ := SD T h
  obtain ⟨k, -, k0, -, hk, -⟩ := Dc T h M
  haveI := h.dim_finite 7; haveI := h.dim_finite 11; haveI := h.dim_finite S.order
  have ad := core_dim h fun μ => (ab μ).1
  obtain ⟨p, pr, -, pi, p0⟩ := LP T h (core T) (Submodule.finiteDimensional_of_le ad) (core_rot h)
    (core_static SF h fun μ => (ab μ).2.1)
  have ps : p T.φb = T.φb := pi _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have pa (μ) : p (T.abar μ) = T.abar μ :=
    pi _ (Submodule.mem_sup_right (Submodule.subset_span ⟨1, μ, by rw [map_one]; rfl⟩))
  obtain ⟨L⟩ := XuGap.FinitePart.exists_extension
  obtain ⟨Φ, hΦ⟩ := exists_word (T.dim S.order) (fun t => D (Real.exp (-t)) T.φb T.φb) (fun t => hD _ _ _)
    fun t => c (Real.exp (-t)) T.φb T.φb
  obtain ⟨Y', hY'⟩ := finite_part L (T.dim 11) (fun t => Y (Real.exp (-t))) fun t => (hY _).1
  have rot {t : ℝ} (g V z) := coef_rot h (p0 := p0) pr (mean.cov_c t) (mean.cov t) g V z
  let ins : XuGap.MeanInsertion Fr.P Hk.W M.s Φ :=
    { coeff := fun t => coef h p p0 (c (Real.exp (-t))) (D (Real.exp (-t)))
      scalar := .of_forall fun t => by
        rw [hΦ, Model.s, coef_lab, ps, lab_smul, two_smul, two_mul]
      parity := .of_forall fun t => lab_ind fun V z => by
        rw [Fr.sign, Theory.par, rot, coef_lab, Fr.sign]; rfl
      rotate := .of_forall fun t g => lab_ind fun V z => by
        rw [Fr.act g (WardLib.ModelLorentz.cA g) _ _ rfl, rot, coef_lab, Fr.act g (WardLib.ModelLorentz.cA g) _ _ rfl]
      cartan := .of_forall fun t => lab_ind fun V z => by
        let g (t : ℝ) : SL2 := ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)], by
          rw [det_fin_two_of, ← ofReal_mul, ← Real.exp_add]; simp [neg_div]⟩
        refine WardLib.Reducible.ext_dual fun ℓ => ?_
        have a := Hk.act g (fun _ => rfl) V z (ℓ ∘ₗ coef h p p0 (c (Real.exp (-t))) (D (Real.exp (-t))))
        simp only [LinearMap.comp_apply, rot] at a
        rw [coef_lab]
        exact (Hk.act g (fun _ => rfl) _ _ ℓ).unique a }
  have rel : Φ.part L () - (M.C.mean M.s) ^ 2 • M.one = M.F.rightHook.q (XuGap.spinUnit 1) (k⁻¹ • lab T Y' 0) := by
    have q : M.F.rightHook.q (XuGap.spinUnit 1) (k⁻¹ • lab T Y' 0) = lab T (T.δ 0 Y') 0 := by
      have : M.F.rightHook.q (XuGap.spinUnit 1) = M.F.bar 1 := by
        simp [XuGap.HookFrame.q, XuGap.spinEval, XuGap.spinUnit, XuGap.PointMultiplet.rightHook]
      rw [this, map_smul, (hk _ _).1, lab_smul, smul_smul, inv_mul_cancel₀ k0, one_smul, mul_zero]
    rw [q, mean_s M cv]
    refine WardLib.Reducible.ext_dual fun ℓ => ?_
    have a := L.scalar (Φ.local_value L ℓ ())
    have b := hY' (ℓ ∘ₗ inl T ∘ₗ T.δ 0)
    have d := L.limit (small_limit hs ℓ)
    have e : (fun t => ℓ (lab T (D (Real.exp (-t)) T.φb T.φb - T.δ 0 (Y (Real.exp (-t))))
        (c (Real.exp (-t)) T.φb T.φb - v ^ 2))) = (fun t => ℓ (Φ.localSum () t)) -
        (fun _ => ℓ (v ^ 2 • M.one)) - fun t => (ℓ ∘ₗ inl T ∘ₗ T.δ 0) (Y (Real.exp (-t))) := by
      funext t
      simp only [Pi.sub_apply, hΦ, LinearMap.comp_apply, ← map_sub]
      congr 1
      rw [Model.one, inl_apply, lab_smul, lab_sub, lab_sub]; simp
    rw [e, map_sub, map_sub, a, b, L.limit tendsto_const_nhds] at d
    rw [map_sub]
    exact sub_eq_zero.mp d
  exact ⟨{ n := 10, m := 10, hn := le_rfl, hm := le_rfl, S := S, c := c, D := D, mean := mean, Φ := Φ, L := L
           X := ⟨source h Fr, fun g => by
              rw [Model.s, Fr.act g (WardLib.ModelLorentz.cA g) _ _ rfl, (h.φ_scalar _).2], fun g => by
              rw [Model.one, Fr.act g (WardLib.ModelLorentz.cA g) _ _ rfl, map_zero], ins, _, rel, by
              rw [mean_s M cv]; exact pow_ne_zero 2 v0⟩
           word := .of_forall hΦ
           coeff := .of_forall fun t μ => by
            have o (V W : T.L) (a : T.par V = -V) (b : T.par W = W) : c (Real.exp (-t)) V W = 0 ∧
                c (Real.exp (-t)) W V = 0 := by
              have x := mean.cov_c (Real.exp (-t)) (-1, -1) V W
              have y := mean.cov_c (Real.exp (-t)) (-1, -1) W V
              change c _ (T.par V) (T.par W) = _ at x
              change c _ (T.par W) (T.par V) = _ at y
              rw [a, b, map_neg, LinearMap.neg_apply] at x; rw [a, b, map_neg] at y
              exact ⟨by linear_combination (-1 / 2 : ℂ) * x, by linear_combination (-1 / 2 : ℂ) * y⟩
            change coef h p p0 _ _ _ = _
            have z := o _ _ (ab μ).2.1 (h.φ_scalar _).2
            rw [coef_lab, pa, z.1, z.2, add_zero] }⟩

end GoT.WardProof
