import TargetReconstruction.Cone.ThinBounds
import TargetReconstruction.Cone.ThinSide

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function Flux.Bump
open scoped Topology ContDiff
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {d : Fin 4 → Module.End ℂ V} {J : Fin 4 → V} {D : Module.End ℂ V}
  {k : ℕ} {x : Config k} {f : Space → ℝ}

/-- A compact cutoff equal to one near all points evaluates the entire Ward sum. -/
theorem cutoff (H : RightAngles o G) (hd : Derives G d) (F : Flows o G d J D)
    (u : Fin k → V) (hx : Injective x) (hf : Bump f) (h : ∀ i, ∀ᶠ p in 𝓝 (x i), f p = 1) :
    -(∑ μ, weight μ * ∫ p, fderiv ℝ f p (axis μ) • Flux.Bump.corr G J x u μ p) =
      Words.total o G D x u := by
  have hu (μ : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
      ContDiffAt ℝ ∞ (Flux.Bump.field G J x u μ) p :=
    contDiffAt_const.mul (Variation.smoothInsert H hx hp μ)
  let U := Flux.Bump.field G J x u
  have aux (s : Finset (Fin k)) (g : Space → ℝ) (hg : Bump g)
      (e : ∀ i, ∀ᶠ p in 𝓝 (x i), g p = if i ∈ s then 1 else 0) :
      -(∫ p, density g U p) = ∑ i ∈ s, G k x (Flux.hit o D i u) := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      have he (i) : g =ᶠ[𝓝 (x i)] 0 := by simpa [EventuallyEq] using e i
      have hz := (div_zero (F := fun μ => g • U μ)
        (fun μ => smooth_mul (hu μ) hg.1 he) (fun _ => hg.2.smul_right)).2
      have eq (p) : div (fun μ => g • U μ) p = density g U p :=
        div_mul hg.1 he hu (fun _ hp => Variation.zeroDiv H (Variation.conserved hd F) hx hp) p
      simp_rw [eq] at hz
      simp [hz]
    | @insert i s hi ih =>
      obtain ⟨b,hb,bs,bi,bj⟩ := Variation.cutoff hx i
      have eb (j) : ∀ᶠ p in 𝓝 (x j), b p = if j = i then 1 else 0 := by
        by_cases hj : j = i
        · simpa [hj] using bi
        simpa [hj] using bj j hj
      have ec (j) : ∀ᶠ p in 𝓝 (x j), (g-b) p = if j ∈ s then 1 else 0 := by
        filter_upwards [e j,eb j] with p h1 h2
        by_cases hj : j = i <;> simp [h1,h2,hj,hi]
      have ib : Integrable (density b U) := integrable_finsetSum _ fun μ _ =>
        integrable_term hb bs (fun j => ⟨_,eb j⟩) hu μ
      have ig : Integrable (density g U) := integrable_finsetSum _ fun μ _ =>
        integrable_term hg.1 hg.2 (fun j => ⟨_,e j⟩) hu μ
      have eq : density (g-b) U = fun p => density g U p - density b U p := by
        funext p
        simp only [density,fderiv_sub (hg.1.differentiable (by simp) p) (hb.differentiable (by simp) p),
          sub_apply,sub_smul,Finset.sum_sub_distrib]
      have hit : -(∫ p, density b U p) = G k x (Flux.hit o D i u) := by
        rw [integral_density hb bs (fun j => ⟨_,eb j⟩) hu]
        exact Variation.cutoffLaw H hd F k u x hx i b hb bs bi bj
      rw [Finset.sum_insert hi,← hit,← ih (g-b) ⟨hg.1.sub hb,hg.2.sub bs⟩ ec,eq,integral_sub ig ib]
      ring
  have e := aux Finset.univ f hf (by simpa using h)
  rw [integral_density hf.1 hf.2 (fun i => ⟨1,h i⟩) hu] at e
  simp only [Complex.real_smul]
  exact e

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function Heat Flux.Jump
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {d : Fin 4 → Module.End ℂ V} {J : Fin 4 → V} {D : Module.End ℂ V}
  {k R : ℕ} {u : Fin k → V} {t T : ℝ}
  {η : Fin k → ℝ → ℝ} {g : Fin k → E → ℝ}

omit [AddCommGroup V] [Module ℂ V] in
theorem pairOrdered {a b : FWord V} (ht : 0 < t) (hT : t ≤ T) (ha : Slim (t/4) a) (hb : Slim (t/4) b) :
    Ordered (fmove ((T/2) • axis 3) a ++ fmove (back (T/2)) b) := by
  have a' := move_order (slim_order ha) ((T/2) • axis 3)
  have b' := move_order (slim_order hb) (back (T/2))
  refine ⟨fun e he => (List.mem_append.mp he).elim (a'.1 e) (b'.1 e),
    List.pairwise_append.mpr ⟨a'.2,b'.2,?_⟩⟩
  intro e he f hf x hx y hy
  obtain ⟨e,he',rfl⟩ := List.mem_map.mp he
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hf
  have h1 := (abs_lt.mp ((ha.1 e he').2.2 _ (move_mem hx))).1
  have h2 := (abs_lt.mp ((hb.1 f hf').2.2 _ (move_mem hy))).2
  simp only [PiLp.sub_apply,back_time,axis,PiLp.smul_apply,PiLp.single_eq_same,smul_eq_mul,mul_one] at h1 h2
  linarith

theorem centered (H : RightAngles o G) {a b : FWord V} (ht : 0 < t) (hT : t ≤ T)
    (ha : Slim (t/4) a) (hb : Slim (t/4) b) (s : Space) :
    Ordered (fmove (s + (T/2) • axis 3) a ++ fmove (s + back (T/2)) b) ∧
    fcorr G (fmove (s + (T/2) • axis 3) a ++ fmove (s + back (T/2)) b) = pair G a b T := by
  have ho := pairOrdered ht hT ha hb
  have e := And.intro (move_order ho s) (translate H ho s)
  have ap (w w' : FWord V) : fmove s (w ++ w') = fmove s w ++ fmove s w' := by simp [fmove]
  rwa [ap,move_move,move_move] at e

abbrev ins {α : Type} (i : Fin (k+1)) (a : α) (x : Fin k → α) : Fin (k+1) → α :=
  i.insertNth a x

theorem inserted (H : RightAngles o G) (u : Fin k → V) (η g) (v : V) (p : Site R)
    (t T : ℝ) (i : Fin (k+1)) (c : ℂ)
    (he : ∀ x : Config k, ∀ y : Space, kernel η g t x ≠ 0 → plate pulse t (cover R) (y - T • axis 3) ≠ 0 →
      G _ (ins i y (move p x)) (ins i v u) = c * G _ (Fin.cons y (move p x)) (Fin.cons v u))
    (ho : Ordered (List.ofFn (ins i (v,fun y => plate pulse t (cover R) (y - T • axis 3))
      (fun j => (u j,plate (η j) t fun y => g j fun l => y l - (p l : ℕ)))))) :
    Integrable (fun x => c * (kernel η g t x • face G v u R t (move p x) T)) ∧
    (∫ x, c * (kernel η g t x • face G v u R t (move p x) T)) =
      fcorr G (List.ofFn (ins i (v,fun y => plate pulse t (cover R) (y - T • axis 3))
        (fun j => (u j,plate (η j) t fun y => g j fun l => y l - (p l : ℕ))))) := by
  let F := Power.integrand G (ins i (v,fun y => plate pulse t (cover R) (y - T • axis 3))
      (fun j => (u j,plate (η j) t fun y => g j fun l => y l - (p l : ℕ))))
  let Z (z : Space × Config k) := ins i z.1 (move p z.2)
  have mp : MeasurePreserving Z (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => Space) i).symm.comp
      ((MeasurePreserving.id volume).prod (measurePreserving_add_right volume (fun _ => lattice p)))
  have hi : Integrable (F ∘ Z) (volume.prod volume) := mp.integrable_comp_of_integrable (Power.finite_integral H ho)
  have e : (fun x => c * (kernel η g t x • face G v u R t (move p x) T)) =
      fun x => ∫ y, (F ∘ Z) (y,x) := by
    funext x
    rw [face,← integral_smul,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have eq : (fun j => (ins i (v,fun y => plate pulse t (cover R) (y - T • axis 3))
      (fun j => (u j,plate (η j) t fun y => g j fun l => y l - (p l : ℕ))) j).1) = ins i v u := by
      funext j
      cases j using Fin.succAboveCases i <;> simp [ins]
    have prod : (∏ j, plate (η j) t (fun y => g j fun l => y l - (p l : ℕ)) (move p x j)) =
        (kernel η g t x : ℂ) := by
      simp [plate,move,lattice,kernel,ofReal_prod]; rfl
    unfold comp
    simp only [F,Power.integrand,Z,eq]
    rw [Fin.prod_univ_succAbove _ i]
    simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at prod ⊢
    rw [prod,Complex.real_smul]
    by_cases hx : kernel η g t x = 0
    · simp [hx]
    by_cases hy : plate pulse t (cover R) (y - T • axis 3) = 0
    · simp [hy]
    rw [show G _ (i.insertNth y (move p x)) (i.insertNth v u) = _ from he x y hx hy]
    ring
  rw [e,Power.by_index]
  refine ⟨hi.integral_prod_right, (integral_prod_symm _ hi).symm.trans ?_⟩
  exact mp.integral_comp (show MeasurableEmbedding Z from
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Space) i).symm.measurableEmbedding.comp
      ((MeasurableEquiv.refl Space).prodCongr (Homeomorph.addRight (fun _ : Fin k => lattice p)).toMeasurableEquiv).measurableEmbedding) F

theorem swap (W : WordsNode) (H : RightAngles o G) (v : V) (hv : o.par v = -v) (hu : OddLabels o u)
    (x : Config k) (y : Space) (hx : Injective (Fin.cons y x)) :
    G _ (ins (Fin.last k) y x) (ins (Fin.last k) v u) = -1 * G _ (Fin.cons y x) (Fin.cons v u) := by
  obtain ⟨ε,hε,hp⟩ := hu
  have h : Parity o (-1) (Words.pack u x) := by
    refine ⟨List.ofFn ε,List.forall₂_iff_get.mpr ⟨by simp [Words.pack],?_⟩,List.prod_ofFn.trans hp⟩
    intro j hj hj'
    simp only [Words.pack,List.get_ofFn]
    exact hε _
  have h' : Parity o (-1) [(v,y)] :=
    ⟨[-1],List.Forall₂.cons ⟨.inr rfl,by simp [hv]⟩ .nil,by simp⟩
  have a : Words.pack (Fin.cons v u) (Fin.cons y x) = (v,y) :: Words.pack u x := by
    unfold Words.pack; rw [List.ofFn_succ]; simp
  have b : Words.pack (ins (Fin.last k) v u) (ins (Fin.last k) y x) = Words.pack u x ++ [(v,y)] := by
    unfold Words.pack; rw [List.ofFn_succ']; simp [ins,Fin.insertNth_last',List.concat_eq_append]
  have e := (W V o G H).2.2.2 [] [(v,y)] (Words.pack u x) [] _ _
    (by simp only [List.nil_append,List.append_nil,List.cons_append,← a]
        simp only [Apart,places,Words.pack,List.map_ofFn,List.nodup_ofFn,comp_def]; exact hx) h' h
  simp only [List.nil_append,List.append_nil,List.cons_append,← a,← b,Words.corrPack,and_self,if_true] at e
  exact e


theorem inj_plate (hp : Profiles η g) (ht : 0 < t) (hT : t ≤ T) (hR : 1 ≤ R)
    (p : Site R) (x : Config k) (y : Space) (hx : kernel η g t x ≠ 0)
    (hy : plate pulse t (cover R) (y - (-T) • axis 3) ≠ 0) :
    Injective (Fin.cons y (move p x)) := by
  have hw := wideNode _ _ coreBump outerBump _ hR
  have hyt := (abs_lt.mp (small_time pulseBump ht
    ((plate_smooth pulseBump hw ht).2.2 _ (subset_tsupport _ hy)).1)).2
  simp [axis] at hyt
  have h (i : Fin k) : x i 3 / t ∈ tsupport (η i) ∧ sp (x i) ∈ tsupport (g i) := by
    have hn := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn)),
      subset_tsupport _ (right_ne_zero_of_mul hn)⟩
  apply Fin.cons_injective_iff.mpr
  constructor
  · rintro ⟨i,hi⟩
    have e := congrArg (fun a : Space => a 3) hi
    simp [move,lattice] at e
    linarith [(abs_lt.mp (small_time (hp.1 i).1 ht (h i).1)).1]
  intro i j e
  have he := add_right_cancel (show x i + lattice p = x j + lattice p from e)
  by_contra ne
  exact Set.disjoint_left.mp (hp.2.2 i j ne) (h i).2 (by rw [he]; exact (h j).2)

/-- Fubini on the two ordered products. Passing the current through the word changes the sign. -/
theorem transfer (W : WordsNode) (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V)
    d J D (H : RightAngles o G) (F : Flows o G d J D) k (u : Fin k → V) η g
    (hu : OddLabels o u) (hp : Profiles η g) : Transfer G J u η g := by
  intro R hR t ht T hT p
  have hc : Slim (t/4) (plateWord J R t ()) :=
    bump_wide_slim pulseBump (wideNode _ _ coreBump outerBump _ hR) ht ()
  have hw : Slim (t/4) (thinWord u η g R t p) := thin_slim hp ht p
  have up := centered H ht hT hc hw ((T/2) • axis 3)
  have down := centered H ht hT hw hc (back (T/2))
  rw [show (T/2) • axis 3 + (T/2) • axis 3 = T • axis 3 by module,
    show (T/2) • axis 3 + back (T/2) = 0 by simp [back],move_zero] at up
  rw [show back (T/2) + back (T/2) = (-T) • axis 3 by unfold back; module,
    show back (T/2) + (T/2) • axis 3 = 0 by simp [back],move_zero] at down
  let P (s : ℝ) := (J 3,fun y => plate pulse t (cover R) (y - s • axis 3))
  let Y j := (u j,plate (η j) t fun y => g j fun l => y l - (p l : ℕ))
  have e : List.ofFn (ins 0 (P T) Y) = fmove (T • axis 3) (plateWord J R t ()) ++ thinWord u η g R t p := by
    rw [List.ofFn_succ]; simp [ins,Fin.insertNth_zero']; rfl
  have e' : List.ofFn (ins (Fin.last k) (P (-T)) Y) = thinWord u η g R t p ++ fmove ((-T) • axis 3) (plateWord J R t ()) := by
    rw [List.ofFn_succ']; simp [-neg_smul,ins,Fin.insertNth_last',List.concat_eq_append]; rfl
  rw [← e] at up
  rw [← e'] at down
  obtain ⟨i,a⟩ := inserted H u η g (J 3) p t T 0 1 (by intros; simp [ins,Fin.insertNth_zero']) up.1
  obtain ⟨j,b⟩ := inserted H u η g (J 3) p t (-T) (Fin.last k) (-1)
    (fun x y hx hy => swap W H _ (F.odd _) hu _ _ (inj_plate hp ht hT hR p x y hx hy)) down.1
  have eq := (integral_add i j).trans (congrArg₂ (· + ·) (a.trans up.2) (b.trans down.2))
  simpa only [jump,smul_add,sub_eq_add_neg,one_mul,neg_one_mul,Pi.add_apply,smul_neg] using! And.intro (i.add j) eq

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function
open Flux.Jump (sp mk db)
open scoped Topology ContDiff
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {d : Fin 4 → Module.End ℂ V} {J : Fin 4 → V} {D : Module.End ℂ V}
  {k R : ℕ} {u : Fin k → V} {x : Config k} {t T : ℝ}

theorem plate_eq (t T : ℝ) (R : ℕ) (p : Space) :
    plate pulse t (cover R) (p - T • axis 3) = ↑(Flux.Jump.test (cover R) (pulseAt t T) 0 p) := by
  have e : sp (p - T • axis 3) = sp p := by
    funext i
    change (p - T • axis 3) i.castSucc = p i.castSucc
    simp [axis,show i.castSucc ≠ 3 from Fin.castSucc_ne_last i]
  change Complex.ofReal (t⁻¹ * pulse ((p - T • axis 3) 3 / t) * cover R (sp (p - T • axis 3))) = _
  rw [e]
  simp [axis,Flux.Jump.test,pulseAt,Current.profile]

theorem plate_int (H : RightAngles o G) (hx : Injective x) (J : Fin 4 → V) (u : Fin k → V)
    (hR : 1 ≤ R) (ht : 0 < t) (hT : t ≤ |T|) (hx' : ∀ i, |x i 3| < t/4) :
    Integrable (fun p : Space => plate pulse t (cover R) (p - T • axis 3) *
      Flux.Bump.corr G J x u 3 p) := by
  have hw := wideNode _ _ coreBump outerBump R hR
  let f := Flux.Jump.test (cover R) (pulseAt t T) 0
  have hf : Bump f := ⟨Flux.Jump.test_smooth hw.1 (pulse_at_bump ht T).1 _,
    Flux.Jump.test_compact hw.2 (pulse_at_bump ht T).2 _⟩
  have hz (i) : f =ᶠ[𝓝 (x i)] 0 := by
    have hc : Continuous fun p : Space => |p 3| := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (hx' i)] with p hp
    have e : pulseAt t T (p 3) = 0 := by
      by_contra hn
      have h := Current.prof_small pulseBump ht (s := p 3 - T) hn
      have a := abs_sub_le T (p 3) 0
      rw [sub_zero,sub_zero,abs_sub_comm] at a
      linarith
    simp [f,Flux.Jump.test,e]
  have hi : Integrable (f • Flux.Bump.corr G J x u 3) := (Flux.Bump.smooth_mul (x := x) (g := Flux.Bump.corr G J x u 3)
    (fun _ hp => Variation.smoothInsert H hx hp _) hf.1 hz).continuous.integrable_of_hasCompactSupport hf.2.smul_right
  simp only [plate_eq]
  simpa only [← Complex.real_smul] using! hi

theorem time_term (H : RightAngles o G) (hx : Injective x) (J : Fin 4 → V) (u : Fin k → V)
    (hR : 1 ≤ R) (ht : 0 < t) (hT : t ≤ T) (hx' : ∀ i, |x i 3| < t/4) :
    (∫ p : Space, (deriv (gate t T) (p 3) * cover R (sp p)) • Flux.Bump.corr G J x u 3 p) =
      -jump G J u R t x T := by
  unfold jump face
  erw [neg_sub,← integral_sub (plate_int (T := -T) H hx J u hR ht (by rw [abs_neg]; exact hT.trans (le_abs_self _)) hx')
    (plate_int H hx J u hR ht (hT.trans (le_abs_self _)) hx')]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [(gate_deriv ht T _).deriv,Complex.real_smul,plate_eq,Flux.Jump.test,sub_zero,
    sub_mul,ofReal_sub]

theorem balance (H : RightAngles o G) (hd : Derives G d) (F : Flows o G d J D)
    (hx : Injective x) (u : Fin k → V) (hR : 2 ≤ R) (ht : 0 < t)
    (hx' : ∀ i, |x i 3| < t/4) (hs : ∀ i, ‖sp (x i)‖ < 3*(R:ℝ)/2) (hT : t ≤ T) :
    jump G J u R t x T = Words.total o G D x u +
      (-I) * ∑ i, side G J u x R t i T := by
  have hr : 1 ≤ R := by omega
  have hr' : 2 ≤ (R:ℝ) := by exact_mod_cast hR
  have hw := wideNode _ _ coreBump outerBump R hr
  have hg := gate_bump ht hT
  let f := Flux.Jump.test (cover R) (gate t T) 0
  have hf : Bump f := ⟨Flux.Jump.test_smooth hw.1 hg.1 _,Flux.Jump.test_compact hw.2 hg.2 _⟩
  have h (i) : ∀ᶠ p in 𝓝 (x i), f p = 1 := by
    have c : Continuous fun p : Space => p 3 := by fun_prop
    filter_upwards [c.continuousAt.eventually (gate_one ht hT (hx' i)),
      Flux.Jump.proj.continuous.continuousAt.eventually (flat hr' (hs i))] with p hp hp'
    change cover R (sp p) = 1 at hp'
    simp [f,Flux.Jump.test,hp,hp']
  have e := cutoff H hd F u hx hf h
  have deriv_f (μ) (p : Space) : fderiv ℝ f p (axis μ) =
      Flux.Jump.temporal (gate t T) μ (p 3) * Flux.Jump.spatial (cover R) μ (sp p) := by
    simpa only [add_zero,Flux.Jump.mk_sp] using! Flux.Jump.test_deriv hw.1 hg.1 0 μ (p 3) (sp p)
  simp_rw [deriv_f] at e
  rw [Fin.sum_univ_castSucc,show Fin.last 3 = 3 from rfl] at e
  have ne (i : Fin 3) : i.castSucc ≠ 3 := Fin.castSucc_ne_last i
  simp only [Flux.Bump.weight,Flux.Jump.temporal,Flux.Jump.spatial,ne,if_false,if_true,one_mul,
    time_term H hx J u hr ht hT hx',side_eq H hd hx u J hr ht hT _ (away hr' hs _)] at e
  rw [← Finset.mul_sum] at e
  linear_combination e

/-- The common cutoff gives two plates plus three smooth odd side terms. -/
theorem faces (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) d J D
    (H : RightAngles o G) (hd : Derives G d) (hf : FarBounded G) (F : Flows o G d J D) k
    (u : Fin k → V) K (hk : IsCompact K) (hi : ∀ x ∈ K, Injective x) :
    Faces G J u (fun x => Words.total o G D x u) K := by
  intro n
  choose C hC h using side_bound H hd hf u J hk hi n
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,?_⟩
  filter_upwards [inside hk,eventually_ge_atTop 2,eventually_all.mpr h] with R hs hR hb t ht ht' p x hx hx'
  let z := Words.total o G D x u
  have e (T) (hT : t ≤ T) : jump G J u R t (move p x) T =
      z + (-I) * ∑ i, side G J u (move p x) R t i T := by
    have he : Words.total o G D (move p x) u = z :=
      Finset.sum_congr rfl (fun i _ => H.translation k (lattice p) x _ (hi x hx))
    rw [balance H hd F (inj_move p (hi x hx)) u hR ht (by simpa only [move,PiLp.add_apply,site_zero,add_zero] using hx')
      (hs p x hx) hT,he]
  let f := fun T => (-I) * ∑ i, side G J u (move p x) R t i T
  rw [filterEq (g := (fun _ => z) + f) ht e _ _ le_rfl,Times.L_add,Times.L_const,Pi.add_apply]
  change ‖z + Times.L t (n+1) f t - z‖ ≤ _
  rw [add_sub_cancel_left,show Times.L t (n+1) f t =
    (-I) * ∑ i, Times.L t (n+1) (side G J u (move p x) R t i) t from
      filterSum (side G J u (move p x) R t) _ _ _,norm_mul,norm_neg,norm_I,one_mul,
      Finset.sum_mul,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i t ht ht' p x hx)

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone

/-- N11. The flux through two smeared plates gives the Ward identity on the time-zero hyperplane. -/
theorem thin_of (W : WordsNode) : ThinNode :=
  Thin.assemble W Thin.parity Thin.near Thin.faces Thin.transfer Thin.schwarz Thin.lower Thin.decay

end TargetReconstruction.Cone
