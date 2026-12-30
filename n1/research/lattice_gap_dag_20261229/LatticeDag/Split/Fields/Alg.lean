import LatticeDag.Split.Fields.ATrans
import LatticeDag.Scalar

/-!
# Words as a free algebra, and limits of products of centered fields
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit
open scoped ComplexConjugate

/-- Linear combinations of words. -/
abbrev FA := MonoidAlgebra ℂ (FreeMonoid Mark)

def mon (w : Word) : FA := MonoidAlgebra.of ℂ (FreeMonoid Mark) (FreeMonoid.ofList w)

theorem mon_nil : mon [] = 1 := map_one _
theorem mon_append (u v : Word) : mon (u ++ v) = mon u * mon v := by
  rw [mon, FreeMonoid.ofList_append, map_mul]; rfl
theorem mon_cons (p : Mark) (v : Word) : mon (p :: v) = mon [p] * mon v := mon_append [p] v

theorem fa_ind {p : FA → Prop} (a : FA) (hm : ∀ w, p (mon w)) (ha : ∀ a b, p a → p b → p (a + b)) (hs : ∀ (c : ℂ) a, p a → p (c • a)) : p a :=
  MonoidAlgebra.induction_on a (fun w => hm w.toList) ha hs

theorem fa_ext {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : FA →ₗ[ℂ] M} (h : ∀ w, f (mon w) = g (mon w)) (a : FA) : f a = g a := by
  refine fa_ind (p := fun a => f a = g a) a h (fun a b ha hb => ?_) fun c a ha => ?_ <;> beta_reduce at *
  · rw [map_add, map_add, ha, hb]
  · rw [map_smul, map_smul, ha]

/-! ## The adjoint -/

/-- The reflection of a linear combination of words. -/
def dagHom (θ : Fin 4 → Label → Label) : FA →+* FAᵐᵒᵖ :=
  MonoidAlgebra.liftNCRingHom ((algebraMap ℂ FAᵐᵒᵖ).comp (starRingEnd ℂ))
    (FreeMonoid.lift fun p => MulOpposite.op (mon [reflM θ 0 p])) fun c w => Algebra.commutes (A := FAᵐᵒᵖ) (conj c) _

def dag (θ : Fin 4 → Label → Label) (a : FA) : FA := (dagHom θ a).unop

variable {θ : Fin 4 → Label → Label}

theorem dag_mul (a b : FA) : dag θ (a * b) = dag θ b * dag θ a := by simp [dag]
theorem dag_add (a b : FA) : dag θ (a + b) = dag θ a + dag θ b := by simp [dag]
theorem dag_sub (a b : FA) : dag θ (a - b) = dag θ a - dag θ b := by simp [dag]
theorem dag_one : dag θ 1 = 1 := by simp [dag]
theorem dag_sum {ι : Type*} (s : Finset ι) (a : ι → FA) : dag θ (∑ i ∈ s, a i) = ∑ i ∈ s, dag θ (a i) := by
  rw [dag, map_sum]; exact map_sum (MulOpposite.opAddEquiv (α := FA)).symm _ _

theorem dag_smul (c : ℂ) (a : FA) : dag θ (c • a) = conj c • dag θ a := by
  have e : dagHom θ (algebraMap ℂ FA c) = algebraMap ℂ FAᵐᵒᵖ (conj c) := by
    have : (algebraMap ℂ FA c) = MonoidAlgebra.single 1 c := rfl
    rw [this]
    refine (MonoidAlgebra.liftNC_single _ _ _ _).trans ?_
    simp
  rw [Algebra.smul_def, dag_mul]
  unfold dag
  rw [e, MulOpposite.algebraMap_apply, MulOpposite.unop_op, ← Algebra.commutes, ← Algebra.smul_def]

theorem dag_gen (p : Mark) : dag θ (mon [p]) = mon [reflM θ 0 p] := by
  have : mon [p] = MonoidAlgebra.single (FreeMonoid.of p) 1 := rfl
  rw [dag, this]
  refine (congrArg MulOpposite.unop (MonoidAlgebra.liftNC_single _ _ _ _)).trans ?_
  simp only [map_one, one_mul, AddMonoidHom.coe_coe, FreeMonoid.lift_eval_of, MulOpposite.unop_op]

theorem dag_mon (w : Word) : dag θ (mon w) = mon (reflW θ 0 w) := by
  induction w with
  | nil => rw [mon_nil, dag_one]; exact mon_nil.symm
  | cons p w ih =>
    rw [mon_cons, dag_mul, ih, dag_gen, ← mon_append]
    simp [reflW]

/-! ## The expectation of a linear combination -/

section expectation
variable {tr : Trajectory} (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ)

def act : FA →ₐ[ℂ] (XuGap.ActualFiniteSU2OverlapU01.Config (tr.size i N) → Obs (tr.size i N)) :=
  MonoidAlgebra.lift ℂ (FreeMonoid Mark) _ (FreeMonoid.lift fun p => R.smear i N p.1 p.2 - z i N p.1 p.2 • 1)

theorem act_gen (p : Mark) : act R z i N (mon [p]) = R.smear i N p.1 p.2 - z i N p.1 p.2 • 1 := by
  rw [act, mon, MonoidAlgebra.lift_of]
  simp [FreeMonoid.lift_apply]

theorem act_mon (w : Word) : act R z i N (mon w) = wordObs R z i N w := by
  induction w with
  | nil => rw [mon_nil, map_one]; rfl
  | cons p w ih =>
    rw [mon_cons, map_mul, ih, act_gen]
    funext U
    simp only [Pi.mul_apply, wordObs, List.map_cons, List.prod_cons, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]

theorem act_good (a : FA) : act R z i N a ∈ Compact.Good (tr.size i N) := by
  refine fa_ind (p := fun a => act R z i N a ∈ Compact.Good (tr.size i N)) a (fun w => ?_) (fun a b ha hb => ?_) fun c a ha => ?_ <;> beta_reduce at *
  · induction w with
    | nil => rw [mon_nil, map_one]; exact good_const 1
    | cons p w ih =>
      rw [mon_cons, map_mul, act_gen]
      exact good_mul ((Compact.Good _).sub_mem (good_smear R i N _ _) ((Compact.Good _).smul_mem _ (good_const 1))) ih
  · rw [map_add]; exact add_mem ha hb
  · rw [map_smul]; exact (Compact.Good _).smul_mem _ ha

def Wv : FA →ₗ[ℂ] ℂ where
  toFun a := expect (tr.β i N) (tr.m i N) (act R z i N a)
  map_add' a b := by rw [map_add, expect_add _ _ (act_good R z i N a) (act_good R z i N b)]
  map_smul' c a := by rw [map_smul, expect_smul]; rfl

theorem Wv_mon (w : Word) : Wv R z i N (mon w) = wordVal R z i N w := by
  change expect _ _ (act R z i N (mon w)) = _
  rw [act_mon]; rfl

/-- The word of centered fields from elements whose image is the field up to a constant. -/
theorem corrA_eq (hv : vac tr i N ≠ 0) (ps : List (FA × Mark)) (h : ∀ p ∈ ps, ∃ c : ℂ, act R z i N p.1 = R.smear i N p.2.1 p.2.2 - c • 1) :
    corrA R i N (ps.map Prod.snd) = Wv R z i N (ps.map fun p => p.1 - Wv R z i N p.1 • 1).prod := by
  have one : ∀ p ∈ ps, act R z i N (p.1 - Wv R z i N p.1 • 1) = R.field i N p.2.1 p.2.2 := fun p hp => by
    obtain ⟨c, hc⟩ := h p hp
    have e : Wv R z i N p.1 = expect (tr.β i N) (tr.m i N) (R.smear i N p.2.1 p.2.2) - c := by
      change expect _ _ (act R z i N p.1) = _
      rw [hc]; exact expect_centred hv (good_smear R i N _ _) _
    rw [map_sub, map_smul, map_one, hc, e, field_eq, sub_smul]
    funext U
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Algebra.algebraMap_eq_smul_one]
    abel
  change _ = expect _ _ (act R z i N _)
  rw [map_list_prod, List.map_map, corrA]
  congr 1
  funext U
  have e : ps.map (act R z i N ∘ fun p => p.1 - Wv R z i N p.1 • 1) = ps.map fun p => R.field i N p.2.1 p.2.2 :=
    List.map_congr_left one
  rw [e]
  clear e one h
  induction ps with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.prod_cons, Pi.mul_apply, ih]

/-! ## Linear combinations of one field -/

/-- `∑ c v • (g v, f)`. -/
def lin (s : Finset Label) (c : Label → ℂ) (g : Label → Label) (f : Test) : FA := ∑ v ∈ s, c v • mon [(g v, f)]

theorem smear_sum (s : Finset Label) (c : Label → ℂ) (g : Label → Label) (f : Test) :
    R.smear i N (∑ v ∈ s, c v • g v) f = ∑ v ∈ s, c v • R.smear i N (g v) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := smear_smul_left R i N 0 0 f
    simpa using this
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, smear_add_left, smear_smul_left, ih]

theorem act_lin (s : Finset Label) (c : Label → ℂ) (g : Label → Label) (f : Test) :
    act R z i N (lin s c g f) = R.smear i N (∑ v ∈ s, c v • g v) f - (∑ v ∈ s, c v * z i N (g v) f) • 1 := by
  rw [lin, map_sum, smear_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, act_gen, smul_sub, smul_smul]

end expectation

theorem dag_lin (s : Finset Label) (c : Label → ℂ) (f : Test) :
    dag θ (lin s c id f) = lin s (fun v => conj (c v)) (θ 0) (reflT 0 f) := by
  rw [lin, dag_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [dag_smul, dag_gen]; rfl

/-! ## Limits -/

/-- The linear extension of the limits of the words. -/
def limW (W : ℕ → FA →ₗ[ℂ] ℂ) (𝒰 : Filter ℕ) : FA →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun w : FreeMonoid Mark => limUnder 𝒰 fun N => W N (mon w.toList)

theorem limW_mon (W : ℕ → FA →ₗ[ℂ] ℂ) (𝒰 : Filter ℕ) (w : Word) : limW W 𝒰 (mon w) = limUnder 𝒰 fun N => W N (mon w) := by
  have : mon w = Finsupp.single (FreeMonoid.ofList w) 1 := rfl
  rw [this]
  refine (Finsupp.linearCombination_single ℂ _ _).trans ?_
  rw [one_smul]; rfl

/-- The span of a set of words. -/
def spanW (𝒢 : Set Word) : Submodule ℂ FA := Submodule.span ℂ (mon '' 𝒢)

theorem lim_span {W : ℕ → FA →ₗ[ℂ] ℂ} {𝒰 : Filter ℕ} {l : FA →ₗ[ℂ] ℂ} {𝒢 : Set Word} (h : ∀ w ∈ 𝒢, Tendsto (fun N => W N (mon w)) 𝒰 (𝓝 (l (mon w))))
    {a : FA} (ha : a ∈ spanW 𝒢) : Tendsto (fun N => W N a) 𝒰 (𝓝 (l a)) := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨w, hw, rfl⟩ := hx; exact h w hw
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul c x _ hx => simpa only [map_smul, smul_eq_mul] using hx.const_mul c

/-- Products of centered factors converge, if the products of all sublists do. -/
theorem prod_lim {W : ℕ → FA →ₗ[ℂ] ℂ} {𝒰 : Filter ℕ} {l : FA →ₗ[ℂ] ℂ} {C : Submodule ℂ FA} (hC : ∀ a ∈ C, Tendsto (fun N => W N a) 𝒰 (𝓝 (l a)))
    (xs : List FA) (hx : ∀ x ∈ xs, x ∈ C) : ∀ u : FA, (∀ s : List FA, s.Sublist xs → u * s.prod ∈ C) →
      Tendsto (fun N => W N (u * (xs.map fun x => x - W N x • 1).prod)) 𝒰 (𝓝 (l (u * (xs.map fun x => x - l x • 1).prod))) := by
  induction xs with
  | nil => intro u h; simpa using hC _ (h [] (List.Sublist.refl _))
  | cons x t ih =>
    intro u h
    have ih := ih fun y hy => hx y (by simp [hy])
    have h1 := ih (u * x) fun s hs => by simpa [mul_assoc] using h (x :: s) (hs.cons₂ x)
    have h2 := ih u fun s hs => h s (hs.cons x)
    have e : ∀ (c : ℂ) (T : FA), u * ((x - c • 1) * T) = u * x * T - c • (u * T) := fun c T => by
      rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
    simp only [List.map_cons, List.prod_cons, e, map_sub, map_smul, smul_eq_mul]
    exact h1.sub ((hC x (hx x (by simp))).mul h2)

/-! ## Products of linear combinations -/

/-- The combinations of single fields with labels in `𝓥` and the test function `f`. -/
def single (𝓥 : Finset Label) (f : Test) : Submodule ℂ FA := spanW {w | ∃ v ∈ 𝓥, w = [(v, f)]}

theorem lin_single {𝓥 : Finset Label} {s : Finset Label} (c : Label → ℂ) {g : Label → Label} (f : Test) (h : ∀ v ∈ s, g v ∈ 𝓥) :
    lin s c g f ∈ single 𝓥 f :=
  Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨g v, h v hv, rfl⟩, rfl⟩)

/-- Words with the tests `fs` and labels in `𝓥`. -/
def Choice (𝓥 : Finset Label) (fs : List Test) : Set Word := {w | w.map Prod.snd = fs ∧ ∀ p ∈ w, p.1 ∈ 𝓥}

theorem spanW_mul {𝒢 𝒢' 𝒢'' : Set Word} (h : ∀ u ∈ 𝒢, ∀ v ∈ 𝒢', u ++ v ∈ 𝒢'') {a b : FA} (ha : a ∈ spanW 𝒢) (hb : b ∈ spanW 𝒢') :
    a * b ∈ spanW 𝒢'' := by
  have := Submodule.mul_mem_mul ha hb
  unfold spanW at this
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨u ++ v, h u hu v hv, mon_append u v⟩

theorem prod_choice {𝓥 : Finset Label} (ps : List (FA × Test)) (h : ∀ p ∈ ps, p.1 ∈ single 𝓥 p.2) :
    (ps.map Prod.fst).prod ∈ spanW (Choice 𝓥 (ps.map Prod.snd)) := by
  induction ps with
  | nil => exact Submodule.subset_span ⟨[], ⟨rfl, by simp⟩, mon_nil⟩
  | cons p t ih =>
    have e : ((p :: t).map Prod.fst).prod = p.1 * (t.map Prod.fst).prod := by rw [List.map_cons, List.prod_cons]
    rw [e, List.map_cons]
    refine spanW_mul ?_ (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
    rintro _ ⟨v, hv, rfl⟩ w ⟨hw, hw'⟩
    refine ⟨by simp [hw], ?_⟩
    exact List.forall_mem_cons.2 ⟨hv, hw'⟩

end LatticeDag.Split
