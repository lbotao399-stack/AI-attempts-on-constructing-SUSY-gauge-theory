import Recon.Proof.KernelWords
import LatticeGap.Checks.NotZero

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit LatticeGap.Zero

namespace Recon.Regular

theorem app_upd {α : Type*} {m n : ℕ} [DecidableEq (Fin m)] (V : Fin m → α) (W : Fin n → α) (i : Fin m) (a : α) :
    Fin.append (update V i a) W = update (Fin.append V W) (Fin.castAdd n i) a := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · by_cases e : j = i
    · subst e; simp
    · have : Fin.castAdd n j ≠ Fin.castAdd n i := fun h => e (Fin.castAdd_injective m n h)
      simp [e, this]
  · have : Fin.natAdd m j ≠ Fin.castAdd n i := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp [this]

theorem append_mp (m n : ℕ) : ∃ e : (Fin m → E4) × (Fin n → E4) ≃ᵐ (Fin (m + n) → E4), MeasurePreserving e ∧
    ∀ p, e p = Fin.append p.1 p.2 := by
  let a := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => E4)
  let b := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => E4) (finSumFinEquiv (m := m) (n := n))
  refine ⟨a.symm.trans b, (volume_measurePreserving_sumPiEquivProdPi_symm _).trans (volume_measurePreserving_piCongrLeft _ _), fun p => ?_⟩
  funext j
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
  change (Equiv.piCongrLeft (fun _ : Fin (m + n) => E4) finSumFinEquiv) (a.symm p) (finSumFinEquiv j) = _
  rw [Equiv.piCongrLeft_apply_apply]
  cases j <;> simp [a] <;> rfl

theorem append_cont (m n : ℕ) : Continuous fun p : (Fin m → E4) × (Fin n → E4) => Fin.append p.1 p.2 := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

theorem away_open {T : Theory} (l : Word T.L) (m : ℕ) : IsOpen (Away l m) := by
  have : Away l m = {x | Injective x} ∩ ⋂ i, {x | ∀ f ∈ tests l, x i ∉ tsupport f} := by ext x; simp [Away]
  rw [this]
  refine (injective_open m).inter (isOpen_iInter_of_finite fun i => ?_)
  have k : ∀ L : List Test, IsOpen {x : Fin m → E4 | ∀ f ∈ L, x i ∉ tsupport f} := fun L => by
    induction L with
    | nil => simp
    | cons f L ih =>
      have : {x : Fin m → E4 | ∀ g ∈ f :: L, x i ∉ tsupport g} = {x | x i ∉ tsupport f} ∩ {x | ∀ g ∈ L, x i ∉ tsupport g} := by ext; simp
      rw [this]
      exact ((isClosed_tsupport (f : E4 → ℂ)).isOpen_compl.preimage (continuous_apply i)).inter ih
  exact k _

/-- `m` shrinking densities. -/
theorem prod_lim {m : ℕ} {x₀ : Fin m → E4} {f : Fin m → ℕ → Test} (h : ∀ i, ShrinksTo (x₀ i) (f i)) {G : (Fin m → E4) → ℂ}
    {S : Set (Fin m → E4)} (oS : IsOpen S) (hx : x₀ ∈ S) (hG : ContinuousOn G S) :
    Tendsto (fun n => ∫ x : Fin m → E4, G x * ∏ i, f i n (x i)) atTop (𝓝 (G x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (oS.mem_nhds hx)) (ε / 2) (by positivity)
  obtain ⟨t, t0, ht⟩ := Metric.isOpen_iff.mp oS _ hx
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min r0 t0)
  refine ⟨N, fun n hn => ?_⟩
  have small : 1 / ((n : ℝ) + 1) < min r t :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
  set B : Set (Fin m → E4) := Metric.closedBall x₀ (1 / ((n : ℝ) + 1)) with hB
  have BS : B ⊆ S := (Metric.closedBall_subset_ball (small.trans_le (min_le_right _ _))).trans ht
  have near (x : Fin m → E4) (z : ∏ i, f i n (x i) ≠ 0) : x ∈ B :=
    (dist_pi_le_iff (by positivity)).mpr fun j => shr_near (h j) (Finset.prod_ne_zero_iff.1 z j (Finset.mem_univ j))
  have pc : Continuous fun x : Fin m → E4 => ∏ i, f i n (x i) :=
    continuous_finset_prod _ fun i _ => (f i n).continuous.comp (continuous_apply i)
  have pi : Integrable fun x : Fin m → E4 => ∏ i, f i n (x i) :=
    Integrable.fintype_prod (𝕜 := ℂ) (E := E4) (f := fun i => (f i n : E4 → ℂ)) fun i => (f i n).integrable
  have i : Integrable fun x : Fin m → E4 => G x * ∏ i, f i n (x i) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := B) fun x hx => near x (right_ne_zero_of_mul hx)).mp ?_
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ((hG.mono BS).mul pc.continuousOn)
  have one : ∫ x : Fin m → E4, ∏ i, f i n (x i) = 1 := by
    rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin m) (E := fun _ => E4) (fun i => (f i n : E4 → ℂ))]
    exact Finset.prod_eq_one fun i _ => (h i n).2.1
  have none : ∫ x : Fin m → E4, ‖∏ i, f i n (x i)‖ = 1 := by
    simp only [norm_prod]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin m) (E := fun _ => E4) (fun i y => ‖f i n y‖)]
    exact Finset.prod_eq_one fun i _ => shr_norm (h i) n
  have d : (∫ x : Fin m → E4, G x * ∏ i, f i n (x i)) - G x₀ = ∫ x : Fin m → E4, (G x - G x₀) * ∏ i, f i n (x i) := by
    simp only [sub_mul]
    rw [integral_sub i (pi.const_mul _), integral_const_mul, one, mul_one]
  rw [dist_eq_norm, d]
  refine (norm_integral_le_of_norm_le (pi.norm.const_mul (ε / 2)) (Eventually.of_forall fun x => ?_)).trans_lt ?_
  · rw [norm_mul]
    by_cases z : ∏ i, f i n (x i) = 0
    · simp [z]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← dist_eq_norm]
      exact (hr ((Metric.mem_closedBall.1 (near x z)).trans_lt (small.trans_le (min_le_left _ _)))).le
  · rw [integral_const_mul, none]; linarith

/-- Shrinking functions at different points beside `l` are finally separated. -/
theorem sep_many {T : Theory} {l : Word T.L} (sl : SepA (tests l)) {m : ℕ} {x : Fin m → E4} (hx : x ∈ Away l m) (V : Fin m → T.L)
    {f : Fin m → ℕ → Test} (h : ∀ i, ShrinksTo (x i) (f i)) :
    ∀ᶠ j in atTop, SepA (tests (List.ofFn (fun i => (V i, f i j)) ++ l)) := by
  have a : ∀ᶠ j in atTop, ∀ i, ∀ g ∈ tests l, Disjoint (tsupport (f i j)) (tsupport g) :=
    eventually_all.2 fun i => free_supp _ (h i) (hx.2 i)
  have b : ∀ᶠ j in atTop, ∀ i k, i ≠ k → Disjoint (tsupport (f i j)) (tsupport (f k j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    by_cases e : i = k
    · simp [e]
    obtain ⟨U, U', oU, oU', xU, yU, d⟩ := t2_separation (hx.1.ne e)
    filter_upwards [small_supp (h i) (oU.mem_nhds xU), small_supp (h k) (oU'.mem_nhds yU)] with j c c' _
    exact d.mono c c'
  filter_upwards [a, b] with j a b
  have s : SepA (List.ofFn fun i => f i j) := (sepA_ofFn _).2 ⟨fun i => shrinks_cpt (h i) j, b⟩
  have e : tests (List.ofFn (fun i => (V i, f i j)) ++ l) = List.ofFn (fun i => f i j) ++ tests l := by
    simp [tests, List.map_ofFn, Function.comp_def]
  rw [e]
  refine ⟨fun g hg => (List.mem_append.1 hg).elim (s.1 g) (sl.1 g), List.pairwise_append.2 ⟨s.2, sl.2, fun g hg g' hg' => ?_⟩⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
  exact a i g' hg'

section
variable {T : Theory} {K : Ker T.L} (cl : Clauses T K) {n : ℕ} (w : Fin n → T.L × Test) (hw : Sp fun j => (w j).2)

/-- The integrand over the word. -/
def ig (K : Ker T.L) (w : Fin n → T.L × Test) (m : ℕ) (V : Fin m → T.L) (x : Fin m → E4) (y : Fin n → E4) : ℂ :=
  K (m + n) (Fin.append x y) (Fin.append V fun j => (w j).1) * ∏ j, (w j).2 (y j)

include cl hw

theorem ig_cont (m : ℕ) (V : Fin m → T.L) : ContinuousOn (uncurry (ig K w m V)) (Away (List.ofFn w) m ×ˢ Set.univ) := by
  rintro ⟨x, y⟩ ⟨hx, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hy : y ∈ box fun j => (w j).2
  · have inj : Injective (Fin.append x y) := by
      have q (i : Fin m) (j : Fin n) : x i ≠ y j := fun e =>
        hx.2 i (w j).2 (by simp only [tests, List.map_ofFn, List.mem_ofFn]; exact ⟨j, rfl⟩) (by change x i ∈ _; rw [e]; exact hy j trivial)
      intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [Fin.append_left, Fin.append_right] <;> intro e
      · rw [hx.1 e]
      · exact absurd e (q i j)
      · exact absurd e.symm (q j i)
      · rw [box_inj hw hy e]
    have k := (cl.smooth (m + n) (Fin.append V fun j => (w j).1)).continuousOn.continuousAt ((injective_open _).mem_nhds inj)
    exact (ContinuousAt.comp (x := (x, y)) (g := fun z => K (m + n) z (Fin.append V fun j => (w j).1))
      (f := fun p : (Fin m → E4) × (Fin n → E4) => Fin.append p.1 p.2) k (append_cont m n).continuousAt).mul
      ((prod_smooth fun j => (w j).2).continuous.comp continuous_snd).continuousAt
  · have : uncurry (ig K w m V) =ᶠ[𝓝 (x, y)] fun _ => 0 := by
      filter_upwards [((box_compact hw).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hy] with p hp
      change _ * _ = _
      rw [prod_out hp, mul_zero]
    exact continuousAt_const.congr this.symm

theorem ig_int (m : ℕ) (V : Fin m → T.L) {x : Fin m → E4} (hx : x ∈ Away (List.ofFn w) m) : Integrable (ig K w m V x) := by
  have c : Continuous (ig K w m V x) := by
    rw [continuous_iff_continuousOn_univ]
    exact (ig_cont cl w hw m V).comp (f := fun y => (x, y)) (by fun_prop) fun y _ => ⟨hx, trivial⟩
  exact c.integrable_of_hasCompactSupport (.intro (box_compact hw) fun y hy => by unfold ig; rw [prod_out hy, mul_zero])

open Classical in
/-- The function of `m` points beside a word. -/
def insG (m : ℕ) (x : Fin m → E4) : MultilinearMap ℂ (fun _ : Fin m => T.L) ℂ where
  toFun V := if x ∈ Away (List.ofFn w) m then ∫ y, ig K w m V x y else 0
  map_update_add' V i a b := by
    by_cases hx : x ∈ Away (List.ofFn w) m
    · simp only [if_pos hx]
      rw [← integral_add (ig_int cl w hw m _ hx) (ig_int cl w hw m _ hx)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [ig, app_upd, MultilinearMap.map_update_add, add_mul]
    · simp [hx]
  map_update_smul' V i c a := by
    by_cases hx : x ∈ Away (List.ofFn w) m
    · simp only [if_pos hx]
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [ig, app_upd, MultilinearMap.map_update_smul, smul_eq_mul, mul_assoc]
    · simp [hx]

theorem insG_cont (m : ℕ) (V : Fin m → T.L) : ContinuousOn (fun x => insG cl w hw m x V) (Away (List.ofFn w) m) := by
  refine (continuousOn_integral_of_compact_support (μ := volume) (f := ig K w m V) (box_compact hw) (ig_cont cl w hw m V) fun x y _ hy => ?_).congr
    fun x hx => ?_
  · unfold ig; rw [prod_out hy, mul_zero]
  · exact if_pos hx

theorem insG_word {ω : Word T.L → ℂ} (rep : Rep K ω) (m : ℕ) (V : Fin m → T.L) (h : Fin m → Test)
    (s : SepA (tests (List.ofFn (fun i => (V i, h i)) ++ List.ofFn w))) :
    ω (List.ofFn (fun i => (V i, h i)) ++ List.ofFn w) = ∫ x : Fin m → E4, insG cl w hw m x V * ∏ i, h i (x i) := by
  obtain ⟨e, mp, he⟩ := append_mp m n
  rw [← List.ofFn_fin_append] at s ⊢
  have sp := (sepA_tests _).1 s
  have i := dens_integrable cl (fun j => (Fin.append (fun i => (V i, h i)) w j).1) sp
  rw [rep _ _ sp, ← mp.integral_comp']
  have i' := (mp.integrable_comp_emb e.measurableEmbedding).2 i
  rw [show (volume : Measure ((Fin m → E4) × (Fin n → E4))) = volume.prod volume from rfl] at i' ⊢
  refine (integral_prod _ i').trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  have lb : (fun j => (Fin.append (fun i => (V i, h i)) w j).1) = Fin.append V fun j => (w j).1 := by
    funext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  have pr (y : Fin n → E4) : ∏ j, (Fin.append (fun i => (V i, h i)) w j).2 (Fin.append x y j) = (∏ i, h i (x i)) * ∏ j, (w j).2 (y j) := by
    rw [Fin.prod_univ_add]; simp
  beta_reduce
  simp only [Function.comp_def, he, lb, pr]
  by_cases z : ∏ i, h i (x i) = 0
  · simp [z]
  have hx : x ∈ Away (List.ofFn w) m := by
    have m1 (i) : x i ∈ tsupport (h i) := subset_tsupport _ (Finset.prod_ne_zero_iff.1 z i (Finset.mem_univ i))
    refine ⟨fun i j q => ?_, fun i f hf => ?_⟩
    · refine by_contra fun ne => ?_
      have := sp.2 (Fin.castAdd n i) (Fin.castAdd n j) fun q => ne (Fin.castAdd_injective _ _ q)
      simp only [Fin.append_left] at this
      exact Set.disjoint_left.1 this (m1 i) (q ▸ m1 j)
    · simp only [tests, List.map_ofFn, List.mem_ofFn] at hf
      obtain ⟨j, rfl⟩ := hf
      have := sp.2 (Fin.castAdd n i) (Fin.natAdd m j) fun q => by have := congrArg Fin.val q; simp at this; omega
      simp only [Fin.append_left, Fin.append_right] at this
      exact Set.disjoint_left.1 this (m1 i)
  have G : insG cl w hw m x V = ∫ y, ig K w m V x y := if_pos hx
  rw [G, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ig]; ring

end

theorem point_insert : PointInsert := by
  intro T K ω cl rep m l sl
  have fin (G : (Fin m → E4) → MultilinearMap ℂ (fun _ : Fin m => T.L) ℂ) (h1 : ∀ V, ContinuousOn (fun x => G x V) (Away l m))
      (h2 : ∀ V, ∀ h : Fin m → Test, SepA (tests (List.ofFn (fun i => (V i, h i)) ++ l)) →
        ω (List.ofFn (fun i => (V i, h i)) ++ l) = ∫ x : Fin m → E4, G x V * ∏ i, h i (x i)) :
      ∀ x ∈ Away l m, ∀ V, ∀ f : Fin m → ℕ → Test, (∀ i, ShrinksTo (x i) (f i)) →
        Tendsto (fun j => ω (List.ofFn (fun i => (V i, f i j)) ++ l)) atTop (𝓝 (G x V)) := fun x hx V f hf =>
    (prod_lim hf (away_open l m) hx (h1 V)).congr' (by filter_upwards [sep_many sl hx V hf] with j s using (h2 V _ s).symm)
  by_cases e : l = []
  · subst e
    have h1 (V) : ContinuousOn (fun x => K m x V) (Away ([] : Word T.L) m) := (cl.smooth m V).continuousOn.mono fun x hx => hx.1
    have h2 (V) (h : Fin m → Test) (s : SepA (tests (List.ofFn (fun i => (V i, h i)) ++ []))) :
        ω (List.ofFn (fun i => (V i, h i)) ++ []) = ∫ x : Fin m → E4, K m x V * ∏ i, h i (x i) := by
      rw [List.append_nil] at s ⊢; exact rep m _ ((sepA_tests _).1 s)
    exact ⟨K m, h1, fun _ => rfl, h2, fin _ h1 h2⟩
  · obtain ⟨n, w, rfl⟩ : ∃ n, ∃ w : Fin n → T.L × Test, l = List.ofFn w := ⟨_, l.get, (List.ofFn_get l).symm⟩
    have hw := (sepA_tests w).1 sl
    exact ⟨insG cl w hw m, insG_cont cl w hw m, fun h => absurd h e, insG_word cl w hw rep m, fin _ (insG_cont cl w hw m) (insG_word cl w hw rep m)⟩

theorem leaf₂ : RegularKernel := regularKernel_of_insert point_insert

end Recon.Regular
#print axioms Recon.Regular.point_insert
#print axioms Recon.Regular.leaf₂
