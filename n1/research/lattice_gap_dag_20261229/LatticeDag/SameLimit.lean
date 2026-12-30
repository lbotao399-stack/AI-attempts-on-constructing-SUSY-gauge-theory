import LatticeDag.OneMap
import LatticeDag.Bounds
import LatticeDag.Xi

/-!
# Fields that are 0 in the limit, and what exact covariance gives

A renormalization may be changed by fields that are 0 in the limit; the limit stays the same. A renormalization that commutes exactly with the
reflections and with parity satisfies `BoundsSplit.Conventions` and `Xi.LatticeParity`.
-/

noncomputable section

open scoped BigOperators Topology
open Filter LatticeGap LatticeDag.Symmetry

namespace LatticeDag.OneMap

variable {tr : Trajectory}

/-! ## Fields that are 0 in the limit -/

/-- A lattice field smeared with `f`, minus its mean value. For `F = fam R V` it is `R.field`. -/
def field (tr : Trajectory) (i N : ℕ) (F : Fam) (f : GoT.Test) (U : XuGap.ActualFiniteSU2OverlapU01.Config (tr.size i N)) : Obs (tr.size i N) :=
  let w : XuGap.ActualFiniteSU2OverlapU01.Config (tr.size i N) → Obs (tr.size i N) := fun U =>
    ∑ x, (tr.a N ^ 4 : ℂ) • (F i N).sum fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P
  w U - algebraMap ℂ _ (expect (tr.β i N) (tr.m i N) w)

def corr (tr : Trajectory) (i N : ℕ) {k : ℕ} (F : Fin k → Fam) (f : Fin k → GoT.Test) : ℂ :=
  expect (tr.β i N) (tr.m i N) fun U => (List.ofFn fun j => field tr i N (F j) (f j) U).prod

theorem corr_fam (R : Renormalization tr) (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → GoT.Test) :
    corr tr i N (fun j => fam R (V j)) f = R.corr i N V f := rfl

/-! ### Correlation functions are linear in each field -/

/-- The smeared field without the subtraction. -/
def smear (tr : Trajectory) (i N : ℕ) (F : Fam) (f : GoT.Test) (U : XuGap.ActualFiniteSU2OverlapU01.Config (tr.size i N)) : Obs (tr.size i N) :=
  ∑ x, (tr.a N ^ 4 : ℂ) • (F i N).sum fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P

theorem field_eq (i N : ℕ) (F : Fam) (f : GoT.Test) : field tr i N F f =
    smear tr i N F f - fun _ => algebraMap ℂ _ (expect (tr.β i N) (tr.m i N) (smear tr i N F f)) := rfl

theorem good_smear (i N : ℕ) (F : Fam) (f : GoT.Test) : smear tr i N F f ∈ Compact.Good (tr.size i N) := by
  have : smear tr i N F f = ∑ x, (tr.a N ^ 4 : ℂ) • ∑ γ ∈ (F i N).support,
      profile γ f (tr.pos i N x) • fun U => polyAt (tr.a N) U x (F i N γ) := by
    funext U; simp [smear, Finsupp.sum, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ =>
    Submodule.smul_mem _ _ (Compact.good_poly _ x _))

theorem good_field (i N : ℕ) (F : Fam) (f : GoT.Test) : field tr i N F f ∈ Compact.Good (tr.size i N) :=
  (Compact.Good _).sub_mem (good_smear i N F f) (Compact.good_const _)

theorem smear_add (i N : ℕ) (F G : Fam) (f : GoT.Test) : smear tr i N (F + G) f = smear tr i N F f + smear tr i N G f := by
  funext U
  simp only [smear, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_add, Finsupp.sum_add_index' (by simp) (by simp)]

theorem smear_smul (i N : ℕ) (c : ℂ) (F : Fam) (f : GoT.Test) : smear tr i N (c • F) f = c • smear tr i N F f := by
  funext U
  simp only [smear, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (c • F i N).sum (fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P) =
      c • (F i N).sum fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P := by
    rw [Finsupp.sum_smul_index' fun γ => by simp, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun γ _ => by rw [map_smul, smul_comm]
  rw [h, smul_comm c]

theorem field_add (i N : ℕ) (F G : Fam) (f : GoT.Test) : field tr i N (F + G) f = field tr i N F f + field tr i N G f := by
  simp only [field_eq, smear_add, Compact.expect_add _ _ (good_smear i N F f) (good_smear i N G f), map_add]
  funext U; simp only [Pi.add_apply, Pi.sub_apply]; abel

theorem field_smul (i N : ℕ) (c : ℂ) (F : Fam) (f : GoT.Test) : field tr i N (c • F) f = c • field tr i N F f := by
  simp only [field_eq, smear_smul, Compact.expect_smul]
  funext U; simp only [Pi.smul_apply, Pi.sub_apply, smul_sub, map_mul]; rw [← Algebra.smul_def]

theorem corr_eq (i N : ℕ) {k : ℕ} (F : Fin k → Fam) (f : Fin k → GoT.Test) :
    corr tr i N F f = Compact.ev i N fun j => field tr i N (F j) (f j) := by
  unfold corr Compact.ev
  congr 1
  funext U
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  refine Eq.trans ?_ (map_list_prod (Pi.evalRingHom (fun _ : XuGap.ActualFiniteSU2OverlapU01.Config (tr.size i N) => Obs (tr.size i N)) U) _).symm
  rw [List.map_ofFn]
  rfl

theorem upd (i N : ℕ) {k : ℕ} (F : Fin k → Fam) (f : Fin k → GoT.Test) (a : Fin k) (x : Fam) :
    (fun j => field tr i N (Function.update F a x j) (f j)) =
      Function.update (fun j => field tr i N (F j) (f j)) a (field tr i N x (f a)) := by
  funext j
  by_cases e : j = a
  · subst e; simp
  · simp [Function.update_of_ne e]

theorem corr_add (i N : ℕ) {k : ℕ} (F : Fin k → Fam) (f : Fin k → GoT.Test) (a : Fin k) (x y : Fam) :
    corr tr i N (Function.update F a (x + y)) f = corr tr i N (Function.update F a x) f + corr tr i N (Function.update F a y) f := by
  simp only [corr_eq, upd, field_add]
  exact Compact.ev_add i N _ (fun j => good_field i N _ _) a (good_field i N _ _) (good_field i N _ _)

theorem corr_smul (i N : ℕ) {k : ℕ} (F : Fin k → Fam) (f : Fin k → GoT.Test) (a : Fin k) (c : ℂ) (x : Fam) :
    corr tr i N (Function.update F a (c • x)) f = c * corr tr i N (Function.update F a x) f := by
  simp only [corr_eq, upd, field_smul, Compact.ev_smul]

theorem upd_mem {𝓕 : Submodule ℂ Fam} {k : ℕ} {G : Fin k → Fam} (hG : ∀ j, G j ∈ 𝓕) (a : Fin k) {x : Fam} (hx : x ∈ 𝓕) (j : Fin k) :
    Function.update G a x j ∈ 𝓕 := by
  by_cases e : j = a
  · subst e; simpa using hx
  · rw [Function.update_of_ne e]; exact hG j

/-- Compact supports, pairwise disjoint. -/
def Separated {k : ℕ} (f : Fin k → GoT.Test) : Prop :=
  (∀ j, HasCompactSupport (f j)) ∧ ∀ i j, i ≠ j → Disjoint (tsupport (f i)) (tsupport (f j))

theorem separated_of_timeOrdered {k : ℕ} {f : Fin k → GoT.Test} (h : TimeOrdered f) : Separated f := by
  refine ⟨h.1, fun i j e => Set.disjoint_left.2 fun x hx hy => ?_⟩
  rcases lt_or_gt_of_ne e with e | e
  · exact lt_irrefl _ (h.2 i j e x hx x hy)
  · exact lt_irrefl _ (h.2 j i e x hy x hx)

/-- The fields of `𝓕` that are 0 in the limit beside all fields of `𝓕`, for tests with disjoint supports. -/
def null (tr : Trajectory) (𝓕 : Submodule ℂ Fam) : Submodule ℂ Fam where
  carrier := {F | F ∈ 𝓕 ∧ ∀ (k : ℕ) (G : Fin k → Fam) (f : Fin k → GoT.Test) (j : Fin k), (∀ j, G j ∈ 𝓕) → Separated f → G j = F →
    Xi.IterLim (fun i N => corr tr i N G f) 0}
  zero_mem' := by
    refine ⟨zero_mem _, fun k G f j hG hf h => ?_⟩
    have e : ∀ i N, corr tr i N G f = 0 := fun i N => by
      have := corr_smul (tr := tr) i N G f j 0 0
      rwa [zero_smul, zero_mul, ← h, Function.update_eq_self] at this
    simp only [e]
    exact Xi.iterLim_const 0
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, h'⟩
    refine ⟨add_mem hx hy, fun k G f j hG hf e => ?_⟩
    have a := (h k (Function.update G j x) f j (upd_mem hG j hx) hf (by simp)).add
      (h' k (Function.update G j y) f j (upd_mem hG j hy) hf (by simp))
    simp only [← corr_add, ← e, Function.update_eq_self, add_zero] at a
    exact a
  smul_mem' := by
    rintro c x ⟨hx, h⟩
    refine ⟨Submodule.smul_mem _ c hx, fun k G f j hG hf e => ?_⟩
    have a := (h k (Function.update G j x) f j (upd_mem hG j hx) hf (by simp)).mul_left c
    simp only [← corr_smul, ← e, Function.update_eq_self, mul_zero] at a
    exact a

/-- **The same limit.** Two renormalizations that differ by fields that are 0 in the limit have the same limits. -/
theorem limitIs_of_null {R R' : Renormalization tr} {𝓕 : Submodule ℂ Fam} (h : ∀ V, fam R V ∈ 𝓕) (h' : ∀ V, fam R' V - fam R V ∈ null tr 𝓕)
    {S : Schwinger} (l : LimitIs R S) : LimitIs R' S := by
  classical
  have key : ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → GoT.Test), TimeOrdered f → Xi.IterLim (fun i N => R'.corr i N V f) (S k V f) := by
    intro k V f hf
    have step : ∀ A : Finset (Fin k),
        Xi.IterLim (fun i N => corr tr i N (fun j => if j ∈ A then fam R' (V j) else fam R (V j)) f) (S k V f) := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        obtain ⟨b, hb⟩ := l
        exact ⟨fun i => b i k V f, by simpa [corr_fam] using (hb k V f hf).1, (hb k V f hf).2⟩
      | insert a A ha ih =>
        set G : Fin k → Fam := fun j => if j ∈ A then fam R' (V j) else fam R (V j) with hG
        have mem : ∀ j, G j ∈ 𝓕 := fun j => by
          simp only [hG]
          split
          · simpa using add_mem (h' (V j)).1 (h (V j))
          · exact h _
        have e : (fun j => if j ∈ insert a A then fam R' (V j) else fam R (V j)) =
            Function.update G a (G a + (fam R' (V a) - fam R (V a))) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [hG, ha]
          · simp [hG, hj]
        rw [e]
        have t := (h' (V a)).2 k (Function.update G a (fam R' (V a) - fam R (V a))) f a (upd_mem mem a (h' (V a)).1)
          (separated_of_timeOrdered hf) (by simp)
        have s := ih.add t
        simp only [corr_add, Function.update_eq_self, add_zero] at s ⊢
        exact s
    simpa [corr_fam] using step Finset.univ
  choose! b hb hc using key
  exact ⟨fun i k V f => b k V f i, fun k V f hf => ⟨hb k V f hf, hc k V f hf⟩⟩

/-! ### Fermion parity -/

/-- Fermion parity of the observables of one lattice. -/
def obsPar (n : ℕ) [NeZero n] : Obs n →ₐ[ℂ] Obs n := FreeAlgebra.lift ℂ fun s => -FreeAlgebra.ι ℂ s

section
variable {n : ℕ} [NeZero n]

theorem obsPar_mon (l : List (XuGap.ActualFiniteSU2OverlapU01.Slot n)) : obsPar n (Exchange.mon l) = (-1 : ℂ) ^ l.length • Exchange.mon l := by
  induction l with
  | nil => simp [Exchange.mon_nil]
  | cons i l ih => rw [Exchange.mon_cons, map_mul, ih, obsPar, FreeAlgebra.lift_ι_apply]; simp [pow_succ]

/-- The integral does not see the parity. -/
theorem berezin_obsPar (U : XuGap.ActualFiniteSU2OverlapU01.Config n) (m : ℝ) (x : Obs n) : berezin U m (obsPar n x) = berezin U m x := by
  induction Exchange.mem_mon x using Submodule.span_induction with
  | zero => simp
  | add a b _ _ h h' => simp only [map_add, h, h']
  | smul c a _ h => simp only [map_smul, h]
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [obsPar_mon, map_smul]
    rcases Nat.even_or_odd l.length with e | e
    · rw [e.neg_one_pow, one_smul]
    · have : (l.length : ZMod 2) = 1 := by
        obtain ⟨t, ht⟩ := e
        rw [ht]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; simp
      rw [Exchange.berezin_eq, Exchange.berezinOf_odd _ (Submodule.subset_span ⟨l, this, rfl⟩), smul_zero]

theorem expect_obsPar (β m : ℝ) (O : XuGap.ActualFiniteSU2OverlapU01.Config n → Obs n) :
    expect β m (fun U => obsPar n (O U)) = expect β m O := by
  simp only [expect, berezin_obsPar]

theorem factorAt_par (U : XuGap.ActualFiniteSU2OverlapU01.Config n) (x : XuGap.ActualFiniteSU2OverlapU01.Site n) (p : Factor) :
    obsPar n (factorAt U x p) = (if Exchange.isGluino p then (-1 : ℂ) else 1) • factorAt U x p := by
  obtain ⟨g | g, c⟩ := p
  · simp [Exchange.isGluino, factorAt]
  · simp [Exchange.isGluino, factorAt, row, obsPar]

theorem polyAt_par (a : ℝ) (U : XuGap.ActualFiniteSU2OverlapU01.Config n) (x : XuGap.ActualFiniteSU2OverlapU01.Site n) (P : Raw) :
    polyAt a U x (par P) = obsPar n (polyAt a U x P) := by
  have : (polyAt a U x).comp par = (obsPar n).comp (polyAt a U x) := by
    refine FreeAlgebra.hom_ext (funext fun p => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, par, polyAt, FreeAlgebra.lift_ι_apply, map_smul, factorAt_par]
    exact smul_comm _ _ _
  exact DFunLike.congr_fun this P

end

theorem smear_par (i N : ℕ) (F : Fam) (f : GoT.Test) : smear tr i N (fpar F) f = fun U => obsPar _ (smear tr i N F f U) := by
  funext U
  simp only [smear, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  change ((F i N).mapRange par (map_zero par)).sum _ = _
  rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  exact Finsupp.sum_congr fun γ _ => by rw [polyAt_par, map_smul]

theorem field_par (i N : ℕ) (F : Fam) (f : GoT.Test) : field tr i N (fpar F) f = fun U => obsPar _ (field tr i N F f U) := by
  funext U
  simp only [field_eq, smear_par, expect_obsPar, Pi.sub_apply, map_sub, AlgHom.commutes]

/-- Correlation functions do not change under the parity of all fields at once. -/
theorem corr_par (i N : ℕ) {k : ℕ} (F : Fin k → Fam) (f : Fin k → GoT.Test) : corr tr i N (fun j => fpar (F j)) f = corr tr i N F f := by
  unfold corr
  rw [← expect_obsPar _ _ fun U => (List.ofFn fun j => field tr i N (F j) (f j) U).prod]
  congr 1
  funext U
  rw [map_list_prod, List.map_ofFn]
  simp only [field_par]
  rfl

theorem fpar_fpar (F : Fam) : fpar (fpar F) = F := by
  funext i N; ext1 γ; exact par_par _

theorem null_par {𝓕 : Submodule ℂ Fam} (hp : ∀ F ∈ 𝓕, fpar F ∈ 𝓕) : ∀ F ∈ null tr 𝓕, fpar F ∈ null tr 𝓕 := by
  rintro F ⟨hF, h⟩
  refine ⟨hp F hF, fun k G f j hG hf e => ?_⟩
  have := h k (fun j => fpar (G j)) f j (fun j => hp _ (hG j)) hf (by simp only [e, fpar_fpar])
  simpa only [corr_par] using this


/-! ### Reflections -/

/-- **Leaf.** The integral over the links and the gluino is reflection symmetric on each lattice: the reflected fields in the opposite order have the
complex conjugate correlation function. The action of the overlap operator goes to the action of the reflected links; the seam, where the gluino
changes its sign, moves by one site, and the tests do not touch it. A change of variables in a finite integral.
It gives `null_refl`: a reflected null field is null. `final_of_leaves` does not use it.
Source: OA Schedule reflection §5, before (13); OA Antiperiodic hierarchy §4. Owner: upstream, see `WANTED.md`. Closest merged: nothing found. -/
def ReflectedIntegral (tr : Trajectory) : Prop :=
  ∀ (μ : Fin 4) (i N k : ℕ) (F : Fin k → Fam) (f f' : Fin k → GoT.Test),
    (∀ j x, f' j x = star (f j (BoundsSplit.flip (μ + 1) x))) → (∀ j, ∀ x ∈ tsupport (f j), ∀ ν, |x ν| < tr.side i / 2) →
      corr tr i N (fun j => frefl μ (F j.rev)) (fun j => f' j.rev) = star (corr tr i N F f)

theorem sign_sign (μ : Fin 4) (γ : List (Fin 4)) : star (sign μ γ) = sign μ γ ∧ sign μ γ * sign μ γ = 1 := by
  refine ⟨by simp [sign], ?_⟩
  rw [sign, ← mul_pow]; simp

theorem frefl_frefl (μ : Fin 4) (F : Fam) : frefl μ (frefl μ F) = F := by
  funext i N; ext1 γ
  change sign μ γ • refl μ (sign μ γ • refl μ (F i N γ)) = _
  rw [(refl μ).map_smulₛₗ, refl_refl, smul_smul, starRingEnd_apply, (sign_sign μ γ).1, (sign_sign μ γ).2, one_smul]

/-- Compact supports lie in the box of every long period. -/
theorem in_box {k : ℕ} {f : Fin k → GoT.Test} (hf : ∀ j, HasCompactSupport (f j)) :
    ∀ᶠ i in atTop, ∀ j, ∀ x ∈ tsupport (f j), ∀ ν, |x ν| < tr.side i / 2 := by
  refine eventually_all.2 fun j => ?_
  obtain ⟨C, hC⟩ := (hf j).isCompact.isBounded.exists_norm_le
  filter_upwards [tr.side_lim.eventually_gt_atTop (2 * C)] with i hi x hx ν
  have h1 : |x ν| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x ν
  linarith [hC x hx]

theorem reflT_separated (ν : Fin 4) {k : ℕ} {f : Fin k → GoT.Test} (h : Separated f) :
    Separated fun j : Fin k => BoundsSplit.reflT ν (f j.rev) := by
  refine ⟨fun j => ?_, fun i j e => Set.disjoint_left.2 fun x hx hy => ?_⟩
  · have K : IsCompact (BoundsSplit.flip ν ⁻¹' tsupport (f j.rev)) :=
      (BoundsSplit.flip ν).toHomeomorph.isCompact_preimage.2 (h.1 j.rev)
    exact K.of_isClosed_subset (isClosed_tsupport _) fun x hx => BoundsSplit.reflT_supp hx
  · exact Set.disjoint_left.1 (h.2 i.rev j.rev fun h => e (Fin.rev_injective h)) (BoundsSplit.reflT_supp hx) (BoundsSplit.reflT_supp hy)

theorem iterLim_star {F : ℕ → ℕ → ℂ} {c : ℂ} (h : Xi.IterLim F c) : Xi.IterLim (fun i N => star (F i N)) (star c) := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨fun i => star (b i), h1.mono fun i h => h.star, h2.star⟩

/-- The reflection of a field that is 0 in the limit is 0 in the limit. The reflected tests in the opposite order still have disjoint supports, so
no order has to be restored. -/
theorem null_refl (h : ReflectedIntegral tr) {𝓕 : Submodule ℂ Fam} (h𝓕 : ∀ μ, ∀ F ∈ 𝓕, frefl μ F ∈ 𝓕) (μ : Fin 4) :
    ∀ F ∈ null tr 𝓕, frefl μ F ∈ null tr 𝓕 := by
  rintro F ⟨hF, h0⟩
  refine ⟨h𝓕 μ F hF, fun k G f j hG hf e => ?_⟩
  have hs := reflT_separated (μ + 1) hf
  have a := iterLim_star (h0 k (fun j => frefl μ (G j.rev)) _ j.rev (fun j => h𝓕 μ _ (hG _)) hs (by simp only [Fin.rev_rev, e, frefl_frefl]))
  rw [star_zero] at a
  refine a.congr_ev ((in_box (tr := tr) hs.1).mono fun i hi => Eventually.of_forall fun N => ?_)
  have b := h μ i N k (fun j => frefl μ (G j.rev)) (fun j => BoundsSplit.reflT (μ + 1) (f j.rev)) (fun j => f j.rev)
    (fun j x => by
      change _ = star (star (f j.rev (BoundsSplit.flip (μ + 1) (BoundsSplit.flip (μ + 1) x))))
      rw [BoundsSplit.flip_flip, star_star]) hi
  simp only [Fin.rev_rev, frefl_frefl] at b
  exact b.symm

/-! ## What exact covariance gives -/

/-- The labels with a definite parity. -/
def homogeneous : Set Label := {V | lpar V = V ∨ lpar V = -V}

theorem homogeneous_refl (μ : Fin 4) {V : Label} (h : V ∈ homogeneous) : lrefl μ V ∈ homogeneous := by
  rcases h with h | h
  · exact .inl (by rw [← lrefl_lpar, h])
  · exact .inr (by rw [← lrefl_lpar, h, map_neg])

/-- The products of reflections of one label of definite parity are finitely many labels. -/
theorem orbit {V : Label} (hV : V ∈ homogeneous) (S : Finset (Fin 4)) : ∃ 𝓥 : Finset Label, V ∈ 𝓥 ∧ (∀ W ∈ 𝓥, W ∈ homogeneous) ∧
    (∀ W ∈ 𝓥, -W ∈ 𝓥) ∧ ∀ μ ∈ S, ∀ W ∈ 𝓥, lrefl μ W ∈ 𝓥 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{V, -V}, by simp, ?_, by simp, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨hV, hV.imp (fun h => by rw [map_neg, h]) fun h => by rw [map_neg, h]⟩
  | insert ν S _ ih =>
    obtain ⟨A, h0, h1, h2, h3⟩ := ih
    have neg : ∀ W ∈ A ∪ A.image (lrefl ν), -W ∈ A ∪ A.image (lrefl ν) := by
      intro W hW
      rcases Finset.mem_union.1 hW with h | h
      · exact Finset.mem_union_left _ (h2 W h)
      · obtain ⟨W', h', rfl⟩ := Finset.mem_image.1 h
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨-W', h2 W' h', map_neg _ _⟩)
    have hom : ∀ W ∈ A ∪ A.image (lrefl ν), W ∈ homogeneous := by
      intro W hW
      rcases Finset.mem_union.1 hW with h | h
      · exact h1 W h
      · obtain ⟨W', h', rfl⟩ := Finset.mem_image.1 h
        exact homogeneous_refl ν (h1 W' h')
    refine ⟨A ∪ A.image (lrefl ν), Finset.mem_union_left _ h0, hom, neg, fun μ hμ W hW => ?_⟩
    rcases Finset.mem_union.1 hW with h | h
    · rcases Finset.mem_insert.1 hμ with rfl | hμ
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · exact Finset.mem_union_left _ (h3 μ hμ W h)
    · obtain ⟨W', h', rfl⟩ := Finset.mem_image.1 h
      by_cases e : μ = ν
      · subst e; rw [lrefl_lrefl]; exact Finset.mem_union_left _ h'
      · have m := Finset.mem_union_right A (Finset.mem_image_of_mem (lrefl ν) (h3 μ ((Finset.mem_insert.1 hμ).resolve_left e) W' h'))
        rw [lrefl_comm e]
        rcases hom _ m with q | q
        · rw [q]; exact m
        · rw [q]; exact neg _ m

/-- A label of definite parity has polynomials of this parity. -/
theorem ren_par {R : Renormalization tr} (h : Covariant R) (p : ZMod 2) {V : Label} (e : lpar V = (-1 : ℂ) ^ p.val • V) (i N : ℕ)
    (γ : List (Fin 4)) : R.ren i N V γ ∈ Exchange.RawPar p := by
  rw [rawPar_iff]
  have a := h.par V
  rw [e, map_smul] at a
  exact (DFunLike.congr_fun (congrFun (congrFun a i) N) γ).symm

/-- The even part of a label. -/
def evenPart (V : Label) : Label := (1 / 2 : ℂ) • (V + lpar V)

theorem par_even (V : Label) : lpar (evenPart V) = evenPart V := by
  rw [evenPart, map_smul, map_add, lpar_lpar, add_comm]

theorem odd_eq (V : Label) : V - evenPart V = (1 / 2 : ℂ) • (V - lpar V) := by
  rw [evenPart]; module

theorem par_odd (V : Label) : lpar (V - evenPart V) = -(V - evenPart V) := by
  rw [odd_eq, map_smul, map_sub, lpar_lpar, ← smul_neg, neg_sub]

/-- **`Conventions` for a covariant renormalization.** `D.θ μ` reflects the axis `μ` of `E4`, that is the lattice direction `μ - 1`. -/
theorem conventions_of_covariant {D : BoundsSplit.Notes tr} (h : Covariant D.R) (G : D.G = homogeneous) (θ : ∀ μ V, D.θ μ V = lrefl (μ - 1) V)
    (z : ∀ V, lpar V = -V → ∀ i N f, D.z i N V f = 0) (lin : ∀ i N V, IsLinearMap ℂ (D.z i N V)) : BoundsSplit.Conventions D where
  linear := lin
  span := by
    rw [G, eq_top_iff]
    intro V _
    have h0 : evenPart V ∈ homogeneous := .inl (par_even V)
    have h1 : V - evenPart V ∈ homogeneous := .inr (par_odd V)
    simpa using add_mem (Submodule.subset_span (R := ℂ) h0) (Submodule.subset_span (R := ℂ) h1)
  theta_theta μ V _ := by rw [θ, θ, lrefl_lrefl]
  orbit V hV := by
    rw [G] at hV ⊢
    obtain ⟨A, h0, h1, -, h3⟩ := orbit hV Finset.univ
    exact ⟨A, h0, h1, fun μ W hW => by rw [θ]; exact h3 _ (Finset.mem_univ _) W hW⟩
  parity V hV := by
    rw [G] at hV
    rcases hV with e | e
    · exact ⟨0, ren_par h 0 (by simpa using e), fun h => absurd rfl h⟩
    · exact ⟨1, ren_par h 1 (by simpa [ZMod.val_one] using e), fun _ => z V e⟩

/-- Fermion parity of the limit is fermion parity of the labels. Proved in `Parity.lean` for a renormalization that commutes with parity. -/
def ParityOfLabels (P : Programme) : Prop := ∀ s V, (P.limit s).read (lpar V) = (P.limit s).T.par ((P.limit s).read V)

/-- One choice of the renormalization that respects the splitting `V = p V + (V - p V)` of labels into even and odd parts gives
`LatticeParity`, for all selections at once, also for labels that vanish in the limit. So it is a condition on `X.R0` only. -/
theorem parity_of_split {P : Programme} (X : Xi.Auxiliary P) (p : Label → Label)
    (h0 : ∀ i N V γ, X.R0.ren i N (p V) γ ∈ Exchange.RawPar 0) (h1 : ∀ i N V γ, X.R0.ren i N (V - p V) γ ∈ Exchange.RawPar 1)
    (r0 : ∀ s V, (P.limit s).T.par ((P.limit s).read (p V)) = (P.limit s).read (p V))
    (r1 : ∀ s V, (P.limit s).T.par ((P.limit s).read (V - p V)) = -(P.limit s).read (V - p V)) : Xi.LatticeParity X := by
  refine ⟨fun s _ V h => ⟨p V, ?_, fun i N => h0 i N V⟩, fun s _ V h => ⟨V - p V, ?_, fun i N => h1 i N V⟩⟩
  · have a := r1 s V
    rw [map_sub, map_sub, h, r0] at a
    have b : (2 : ℂ) • ((P.limit s).read V - (P.limit s).read (p V)) = 0 := by rw [two_smul]; nth_rw 1 [a]; exact neg_add_cancel _
    exact (sub_eq_zero.1 ((smul_eq_zero.1 b).resolve_left two_ne_zero)).symm
  · have a := r1 s V
    rw [map_sub, map_sub, h, r0] at a
    have b : (2 : ℂ) • (P.limit s).read (p V) = 0 := by
      have c : -(P.limit s).read (p V) = (P.limit s).read (p V) :=
        add_left_cancel (a := -(P.limit s).read V) (by rw [← sub_eq_add_neg, a]; abel)
      rw [two_smul]; nth_rw 1 [← c]; exact neg_add_cancel _
    rw [map_sub, (smul_eq_zero.1 b).resolve_left two_ne_zero, sub_zero]

theorem latticeParity_of_covariant {P : Programme} (X : Xi.Auxiliary P) (h : Covariant X.R0) (p : ParityOfLabels P) : Xi.LatticeParity X :=
  parity_of_split X evenPart (fun i N V => ren_par h 0 (by simpa using par_even V) i N)
    (fun i N V => ren_par h 1 (by simpa [ZMod.val_one] using par_odd V) i N)
    (fun s V => by rw [← p, par_even]) (fun s V => by rw [← p, par_odd, map_neg])

end LatticeDag.OneMap
