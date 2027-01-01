import TargetReconstruction.Cone.Power
import TargetReconstruction.Cone.Heat
import TargetReconstruction.Cone.SmearCone

namespace TargetReconstruction.Cone.WordEstimate
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {k R : ℕ} {u : Fin k → V} {η : Fin k → ℝ → ℝ} {g : Fin k → (Fin 3 → ℝ) → ℝ}
  {t T : ℝ}

abbrev Site (R : ℕ) := Fin 3 → Fin R
abbrev Pair (R : ℕ) := Site R × Site R

def close (N : ℕ) (z : Pair R) : Prop :=
  ∀ i, (z.1 i).val ≤ (z.2 i).val + N ∧ (z.2 i).val ≤ (z.1 i).val + N

def term (G : Points V) (a b : FWord V) (s : ℝ) :=
  fcorr G (fmove ((s/2) • axis 3) a ++ fmove (-((s/2) • axis 3)) b)

def pair (o : Ops V) (G : Points V) (U : Site R → FWord V) (z : Pair R) (s : ℝ) :=
  term G (fmirror o (U z.1)) (U z.2) s + term G (U z.2) (fmirror o (U z.1)) s

def Local (A : ∀ R, ℝ → Pair R → ℝ → ℂ) :=
  ∃ (K : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ R t, 0 < t → t ≤ 1 → ∀ z T, t ≤ T → ‖A R t z T‖ ≤ B / t^K

def Distant (A : ∀ R, ℝ → Pair R → ℝ → ℂ) :=
  ∃ N : ℕ, ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R t, 0 < t → t ≤ 1 → ∀ z, ¬close N z →
    ContDiff ℝ ∞ (A R t z) ∧ (∀ s, A R t z (-s) = -A R t z s) ∧
    ∀ s, |s| ≤ 1 → ‖iteratedDeriv n (A R t z) s‖ ≤ C

lemma split (G : Points V) (o : Ops V) (U : Site R → FWord V) (s : ℝ) :
    gram o G U s = ∑ z : Pair R, pair o G U z s := by
  simp only [gram, Fintype.sum_prod_type, pair, term, Finset.sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

open scoped Classical in
lemma count (R N : ℕ) :
    (Finset.univ.filter (close (R := R) N)).card ≤ R^3 * (2*N+1)^3 := by
  let S := Finset.univ.filter (close (R := R) N)
  let f : ↥S → Site R × Site (2*N+1) := fun z =>
    (z.val.1, fun i => ⟨(z.val.2 i).val + N - (z.val.1 i).val, by
      have := (Finset.mem_filter.mp z.property).2 i
      omega⟩)
  have h : Injective f := by
    intro a b e
    have h₁ := congrArg Prod.fst e
    refine Subtype.ext (Prod.ext h₁ (funext fun i => Fin.ext ?_))
    have x : (a.val.1 i).val = (b.val.1 i).val := congrArg (fun p : Site R => (p i).val) h₁
    have y := congrArg (fun p : Site R × Site (2*N+1) => (p.2 i).val) e
    dsimp only [f] at y
    have ha := (Finset.mem_filter.mp a.property).2 i
    have hb := (Finset.mem_filter.mp b.property).2 i
    omega
  have b := Fintype.card_le_of_injective f h
  rw [Fintype.card_coe] at b
  simpa [Site] using b

lemma order (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)

lemma sum_bound {ι : Type} (s : Finset ι) (f : ι → ℂ) (B : ℝ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ s.card * B := by
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans_eq (by simp))

/-- Sum the far pairs into a smooth odd function and count the nearby pairs. -/
lemma assemble (o : Ops V) (G : Points V) (U : ∀ R, ℝ → Site R → FWord V)
    (h : Local fun R t => pair o G (U R t)) (f : Distant fun R t => pair o G (U R t)) :
    OddEstimate (fun R t T => ((R:ℂ)^6)⁻¹ * gram o G (U R t) T) 0 (-3) 0 := by
  classical
  obtain ⟨K,B,hB,b⟩ := h
  obtain ⟨N,f⟩ := f
  refine ⟨K, fun n => ?_⟩
  obtain ⟨C,hC,c⟩ := f n
  let D := (((2*N+1 : ℕ) : ℝ)^3) * B
  refine ⟨max C D, fun R hR t ht ht' => ?_⟩
  have hr : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let A := pair o G (U R t)
  let F := Finset.univ.filter fun z : Pair R => ¬close N z
  let S := Finset.univ.filter (close (R := R) N)
  have cf := fun z (hz : z ∈ F) => c R t ht ht' z (Finset.mem_filter.mp hz).2
  have cd : ContDiff ℝ ∞ (fun s => ∑ z ∈ F, A z s) := ContDiff.sum fun z hz => (cf z hz).1
  refine ⟨fun s => ((R:ℂ)^6)⁻¹ * ∑ z ∈ F, A z s, contDiff_const.mul cd, fun s => ?_, fun s _ => ?_, fun T hT _ => ?_⟩
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun z hz => (cf z hz).2.1 s)
  · rename_i hs
    rw [iteratedDeriv_const_mul _ (cd.contDiffAt.of_le (order n)),
      iteratedDeriv_fun_sum (f := A) (fun z hz => (cf z hz).1.contDiffAt.of_le (order n)),
      norm_mul, norm_inv, norm_pow, Complex.norm_natCast, zpow_zero, mul_one]
    have card : (F.card : ℝ) ≤ (R:ℝ)^6 := by
      have p := Finset.card_filter_le Finset.univ (fun z : Pair R => ¬close N z)
      have e : Fintype.card (Pair R) = R^6 := by simp [Pair,Site]; ring
      rw [Finset.card_univ,e] at p
      exact_mod_cast p
    apply le_trans (mul_le_mul_of_nonneg_left (sum_bound F _ C fun z hz => (cf z hz).2.2 s hs) (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right card hC) (by positivity)) ?_
    rw [inv_mul_cancel_left₀ (by positivity)]
    exact le_max_left _ _
  · have e : gram o G (U R t) T = (∑ z ∈ S, A z T) + ∑ z ∈ F, A z T :=
      (split _ _ _ _).trans (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    dsimp only
    rw [e, Pi.zero_apply, sub_zero, mul_add, add_sub_cancel_right, norm_mul, norm_inv,
      norm_pow, Complex.norm_natCast, zpow_neg, zpow_ofNat]
    have card : (S.card : ℝ) ≤ (R:ℝ)^3 * ((2*N+1 : ℕ) : ℝ)^3 := by exact_mod_cast count R N
    apply le_trans (mul_le_mul_of_nonneg_left (sum_bound S _ (B / t^K) fun z _ => b R t ht ht' z T hT) (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right card (by positivity)) (by positivity)) ?_
    apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C D) (by positivity)) (by positivity))
    unfold D
    field_simp
    exact le_rfl

open Heat

def pos (p : Site R) : Space := WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin 4 => ℝ) (Fin.last 3) 0 fun i => ((p i).val : ℝ))

@[simp] lemma time (p : Site R) : pos p 3 = 0 :=
  Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ) (Fin.last 3) 0 (fun i => ((p i).val : ℝ))

@[simp] lemma coord (p : Site R) (i : Fin 3) : pos p i.castSucc = (p i).val := by
  simpa only [Fin.succAbove_last] using!
    (Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) (Fin.last 3) 0 (fun j => ((p j).val : ℝ)) i)

def revTime (η : Fin k → ℝ → ℝ) (i : Fin k) (s : ℝ) := η i.rev (-s)
def revSpace (g : Fin k → (Fin 3 → ℝ) → ℝ) (i : Fin k) := g i.rev
def revLabel (o : Ops V) (u : Fin k → V) (i : Fin k) := o.star (u i.rev)

lemma revProfiles (h : Profiles η g) : Profiles (revTime η) (revSpace g) := by
  have mem (i : Fin k) (s) (hs : s ∈ tsupport (revTime η i)) : -s ∈ tsupport (η i.rev) :=
    closure_minimal (s := support (revTime η i)) (t := (fun x => -x) ⁻¹' tsupport (η i.rev))
      (fun _ hx => subset_tsupport _ hx) ((isClosed_tsupport _).preimage continuous_neg) hs
  refine ⟨fun i => ⟨⟨⟨(h.1 i.rev).1.1.1.comp contDiff_neg,
    (h.1 i.rev).1.1.2.comp_homeomorph (Homeomorph.neg ℝ)⟩, fun s hs => ?_⟩,
    (h.1 i.rev).2⟩, fun i j hij s hs r hr => ?_, fun i j hij =>
      h.2.2 _ _ (Fin.rev_injective.ne hij)⟩
  · simpa using (h.1 i.rev).1.2 _ (mem i s hs)
  · exact neg_lt_neg_iff.mp (h.2.1 _ _ (Fin.rev_lt_rev.mpr hij) _ (mem j r hr) _ (mem i s hs))

lemma reflected_scaled (o : Ops V) (u : Fin k → V) (η g t) :
    fmirror o (scaled u η g t) = scaled (revLabel o u) (revTime η) (revSpace g) t := by
  simp only [fmirror,scaled,List.map_ofFn,Smearing.reverse_fn,List.ofFn_inj,comp_def]
  funext i
  refine Prod.ext rfl (funext fun x => ?_)
  have e : (fun j : Fin 3 => flip x j.castSucc) = fun j : Fin 3 => x j.castSucc :=
    funext fun j => flip_axis (μ := j.castSucc) ((by decide : ∀ i : Fin 3, i.castSucc ≠ 3) j) _
  simp only [plate, revTime, revSpace, flip_time, neg_div, e, conj_ofReal]

omit [AddCommGroup V] [Module ℂ V] in
lemma thin_eq (u : Fin k → V) (η g t) (p : Site R) :
    thinWord u η g R t p = fmove (pos p) (scaled u η g t) := by
  simp only [thinWord, fmove, scaled, List.map_ofFn, comp_def, List.ofFn_inj]
  funext i
  refine Prod.ext rfl (funext fun x => ?_)
  simp [plate]

lemma mirror_spatial (o : Ops V) (w : FWord V) (p : Site R) :
    fmirror o (fmove (pos p) w) = fmove (pos p) (fmirror o w) := by
  have f (x : Space) : flip x - pos p = flip (x-pos p) := by
    simp only [flip,PiLp.sub_apply,time,sub_zero]; abel
  simp only [fmirror,fmove,List.map_reverse,List.map_map,comp_def,f]

omit [AddCommGroup V] [Module ℂ V] in
lemma scaled_slim (h : Profiles η g) (ht : 0 < t) (u : Fin k → V) : Slim (t/4) (scaled u η g t) := by
  have e : pos (0 : Site 1) = 0 := by
    ext i
    refine Fin.lastCases (by exact time _) (fun j => ?_) i
    simp
  simpa only [thin_eq, e, move_zero] using thin_slim (u := u) h ht (0 : Site 1)

lemma ordered_pair (o : Ops V) {a b : FWord V} (ha : Slim (t/4) a) (hb : Slim (t/4) b)
    (ht : 0 < t) (hT : t ≤ T) :
    Ordered (fmove ((T/2) • axis 3) (fmirror o a) ++ fmove (-((T/2) • axis 3)) b) := by
  have h := both o (τ ((T-t)/2) (atTime ht ha)).2 (τ ((T-t)/2) (atTime ht hb)).2
  rw [later ht hT, later ht hT, mirror_move] at h
  exact h

lemma product_bound (P : PowerNode) (r : RightAngles o G) (u : Fin k → V) (h : Profiles η g) :
    ∃ (K : ℕ) (C : ℝ), ∀ t, 0 < t → t ≤ 1 → ∀ T, t ≤ T → ∀ R (p q : Site R),
    ‖term G (fmirror o (thinWord u η g R t p)) (thinWord u η g R t q) T‖ ≤ C / t^K := by
  obtain ⟨K,C,b⟩ := P V o G r k u η g ⟨h.1,h.2.1⟩
  refine ⟨K,C,fun t ht ht' T hT R p q => ?_⟩
  have tr := translate r (ordered_pair o (thin_slim (u := u) h ht p) (thin_slim (u := u) h ht q) ht hT) (-pos p)
  rw [term, ← tr, show ∀ a (w v : FWord V), fmove a (w ++ v) = fmove a w ++ fmove a v from
    fun a w v => List.map_append]
  simp only [thin_eq, mirror_spatial, move_move]
  rw [show -pos p + ((T/2) • axis 3 + pos p) = (T/2) • axis 3 by abel,
    show -pos p + (-((T/2) • axis 3) + pos q) = pos q - pos p - (T/2) • axis 3 by abel]
  exact b t ht ht' T hT _ (by simp)

lemma thin_reflect (o : Ops V) (u : Fin k → V) (η g t) (p : Site R) :
    fmirror o (thinWord u η g R t p) = thinWord (revLabel o u) (revTime η) (revSpace g) R t p := by
  rw [thin_eq,mirror_spatial,reflected_scaled,thin_eq]

/-- Apply the power estimate to the word and to its reflected profiles. -/
lemma nearby (P : PowerNode) (r : RightAngles o G) (u : Fin k → V) (h : Profiles η g) :
    Local fun R t => pair o G (thinWord u η g R t) := by
  obtain ⟨K,C,b⟩ := product_bound P r u h
  obtain ⟨L,D,c⟩ := product_bound P r (revLabel o u) (revProfiles h)
  refine ⟨K+L, |C|+|D|, by positivity, fun R t ht ht' z T hT => ?_⟩
  have e := c t ht ht' T hT R z.2 z.1
  rw [← thin_reflect, ← thin_reflect] at e
  have a := thin_slim (u := u) h ht z.2
  have f := thin_slim (u := u) h ht z.1
  have eq : term G (fmirror o (fmirror o (thinWord u η g R t z.2)))
      (fmirror o (thinWord u η g R t z.1)) T =
      term G (thinWord u η g R t z.2) (fmirror o (thinWord u η g R t z.1)) T := by
    refine same_corr (ordered_pair o (slim_mirror o a) (slim_mirror o f) ht hT)
      (List.rel_append ?_ (same _ _))
    rw [fmove, fmove, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (double r _).imp fun e e' he => ⟨by simp only [he.1], he.2⟩
  rw [eq] at e
  rw [add_div]
  refine (norm_add_le _ _).trans (add_le_add ((b t ht ht' T hT R z.1 z.2).trans ?_) (e.trans ?_))
  all_goals
    refine (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_of_le_one ht.le ht' (by omega))

end
end TargetReconstruction.Cone.WordEstimate
