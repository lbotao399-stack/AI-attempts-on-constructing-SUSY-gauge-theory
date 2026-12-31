import TargetReconstruction.Cone.Gns
import TargetReconstruction.Cone.Steps

/-! Strong differentiation and common translations in the point kernel. -/

namespace TargetReconstruction.Cone.PointModel
open Complex Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Test the mean value bound on a dense span and pass to the norm of the remainder. -/
lemma strong_deriv {S : Type} {v : S → H} (dn : DenseRange (Finsupp.linearCombination ℂ v))
    (f g : ℝ → H) (c : ContinuousAt g 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, HasDerivAt (fun u => ⟪v a, f u⟫_ℂ) ⟪v a, g t⟫_ℂ t) :
    HasDerivAt f (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' := half_pos he
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp
    (h.and (Metric.tendsto_nhds.mp c.tendsto (ε/2) he'))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) hd), self_mem_nhdsWithin]
    with t ht hne
  change t ≠ 0 at hne
  let R (u : ℝ) := f u - u • g 0
  let z := R t - R 0
  have bound (y : H) : ‖⟪y, z⟫_ℂ‖ ≤ ‖y‖ * (ε/2) * ‖t‖ := by
    refine dn.induction_on y (isClosed_le (by fun_prop) (by fun_prop)) fun b => ?_
    let w := Finsupp.linearCombination ℂ v b
    have d (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) :
        HasDerivAt (fun u => ⟪w, R u⟫_ℂ) ⟪w, g s - g 0⟫_ℂ s := by
      have hw : HasDerivAt (fun u => ⟪w, f u⟫_ℂ) ⟪w, g s⟫_ℂ s := by
        simp only [w, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left]
        exact HasDerivAt.fun_sum fun i _ => ((hδ hs).1 i).const_mul _
      have d0 := (hasDerivAt_const s w).inner ℂ ((hasDerivAt_id' s).smul_const (g 0))
      simpa only [R, inner_sub_right, one_smul, inner_zero_left, add_zero] using hw.fun_sub d0
    have m := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun s => ⟪w, g s - g 0⟫_ℂ) (C := ‖w‖ * (ε/2))
      (fun s hs => (d s hs).hasDerivWithinAt)
      (fun s hs => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using (hδ hs).2.le) (norm_nonneg _)))
      (Metric.mem_ball_self hd) ht
    rw [sub_zero, ← inner_sub_right] at m
    exact m
  have bz : ‖z‖ ≤ ε/2 * ‖t‖ := by
    by_cases hz : z = 0
    · rw [hz, norm_zero]; positivity
    have b := bound z
    rw [inner_self_eq_norm_sq_to_K, norm_pow, norm_algebraMap', norm_norm, sq, mul_assoc] at b
    exact le_of_mul_le_mul_left b (norm_pos_iff.mpr hz)
  rw [dist_eq_norm, zero_add, show t⁻¹ • (f t - f 0) - g 0 = t⁻¹ • z by
    simp only [z, R, zero_smul, sub_zero, smul_sub, inv_smul_smul₀ hne]; abel,
    norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hne), mul_comm ‖t‖]
  exact bz.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (norm_pos_iff.mpr hne))

variable {V : Type} {k l : ℕ}

def pack (u : Fin k → V) (x : Fin k → Space) : PWord V := List.ofFn fun i => (u i, x i)

abbrev pv (w : PWord V) := fun i => (w.get i).1
abbrev px (w : PWord V) := fun i => (w.get i).2

lemma unpack (w : PWord V) : pack (pv w) (px w) = w := List.ofFn_get _

lemma join (u : Fin k → V) (x : Fin k → Space) (v : Fin l → V) (y : Fin l → Space) :
    pack u x ++ pack v y = pack (Fin.append u v) (Fin.append x y) := by
  rw [pack, pack, ← List.ofFn_fin_append, pack]
  congr 1
  funext i
  exact Fin.addCases (fun i => by simp) (fun j => by simp) i

lemma moved (w : PWord V) (a : Space) :
    shift a w = pack (pv w) (fun i => px w i + a) := by
  conv_lhs => rw [← unpack w]
  simp only [shift, pack, List.map_ofFn, comp_def]

lemma updated (w : PWord V) (i : Fin w.length) (v : V) :
    w.set i (v, (w.get i).2) = pack (update (pv w) i v) (px w) := by
  apply List.ext_getElem (by simp [pack])
  intro j hj hj'
  have hjw : j < w.length := by simpa using hj
  by_cases e : i.val = j
  · subst j
    simp [pack, px]
  · have ne : (⟨j,hjw⟩ : Fin w.length) ≠ i := by intro b; exact e (congrArg Fin.val b.symm)
    simp [pack, e, update_of_ne ne, pv, px]

lemma apart_pack {u : Fin k → V} {x : Fin k → Space} : Apart (pack u x) ↔ Injective x := by
  simp [Apart, places, pack, List.map_ofFn, comp_def, List.nodup_ofFn]

lemma apart_inj {w : PWord V} (h : Apart w) : Injective (px w) :=
  (apart_pack (u := pv w)).mp (by rwa [unpack])

lemma open_inj {x : Fin k → Space} (hx : Injective x) : ∀ᶠ y in 𝓝 x, Injective y := by
  simp only [Injective, eventually_all]
  intro i j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ _ => e
  have c : Continuous (fun y : Fin k → Space => y i - y j) := by fun_prop
  filter_upwards [c.continuousAt.eventually_ne (sub_ne_zero.mpr (hx.ne e))] with y hy he
  exact (hy (sub_eq_zero.mpr he)).elim

lemma upd_append {α : Type} (u : Fin k → α) (v : Fin l → α) (i : Fin l) (z : α) :
    Fin.append u (update v i z) = update (Fin.append u v) (i.natAdd k) z := by
  funext j
  refine Fin.addCases (fun p => ?_) (fun q => ?_) j
  · rw [update_of_ne (by intro e; have := congrArg Fin.val e; simp at this; omega), Fin.append_left, Fin.append_left]
  · by_cases e : q = i
    · subst q; simp
    · rw [update_of_ne (by simpa using e), Fin.append_right, Fin.append_right, update_of_ne e]

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V}

lemma corr_pack (G : Points V) (u : Fin k → V) (x : Fin k → Space) :
    corr G (pack u x) = G k x u := by
  have h : ∀ n (e : n = k), G n (x ∘ Fin.cast e) (u ∘ Fin.cast e) = G k x u := by rintro _ rfl; rfl
  rw [← h _ (List.length_ofFn (f := fun i => (u i,x i)))]
  simp only [corr, pack, List.get_ofFn, comp_def]
  rfl

lemma diff (r : RightAngles o G) {x : Fin k → Space} (hx : Injective x) (u : Fin k → V) :
    DifferentiableAt ℝ (fun y => G k y u) x :=
  ((r.smooth k u).contDiffAt (open_inj hx)).differentiableAt (by simp)

lemma deriv_points (r : RightAngles o G) (hd : Derives G d) (μ : Fin 4)
    (u : Fin k → V) (v : Fin l → V) (x : Fin k → Space) (y : Fin l → Space)
    (h : Injective (Fin.append x y)) :
    HasDerivAt (fun t : ℝ => G (k+l) (Fin.append x (fun i => y i + t • axis μ)) (Fin.append u v))
      (∑ i, G (k+l) (Fin.append x y) (Fin.append u (update v i (d μ (v i))))) 0 := by
  let A (i : Fin l) : Fin (k+l) → Space := Pi.single (i.natAdd k) (axis μ)
  let z := Fin.append x y
  let w := Fin.append u v
  let f := fun p => G (k+l) p w
  let L := fderiv ℝ f z
  have df : HasFDerivAt f L z := (diff r h w).hasFDerivAt
  have line (a : Fin (k+l) → Space) : HasDerivAt (fun t : ℝ => f (z + t • a)) (L a) 0 :=
    df.comp_hasDerivAt_of_eq 0 (by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add z) (by simp)
  have part (i : Fin l) : L (A i) = G (k+l) z (Fin.append u (update v i (d μ (v i)))) := by
    have p := hd μ (w (i.natAdd k)) _ (i.natAdd k) w z h
    rw [update_eq_self] at p
    have e (t : ℝ) : update z (i.natAdd k) (z (i.natAdd k) + t • axis μ) = z + t • A i := by
      funext j
      by_cases hj : j = i.natAdd k
      · subst j; simp [A]
      · simp [A, hj]
    simp only [e] at p
    rw [upd_append, (line (A i)).unique p]
    simp [w]
  have eq (t : ℝ) : Fin.append x (fun i => y i + t • axis μ) = z + t • ∑ i, A i := by
    funext j
    refine Fin.addCases (fun p => ?_) (fun q => ?_) j
    · have ne (i : Fin l) : p.castAdd l ≠ i.natAdd k := by intro e; have := congrArg Fin.val e; simp at this; omega
      simp [z,A,Finset.sum_apply,ne]
    · simp [z,A,Finset.sum_apply,Pi.single_apply]
  simp only [eq]
  simpa only [map_sum, part] using line (∑ i, A i)

omit [AddCommGroup V] [Module ℂ V] in
lemma move_pack (u : Fin k → V) (x : Fin k → Space) (a : Space) :
    shift a (pack u x) = pack u (fun i => x i + a) := by
  simp only [shift, pack, List.map_ofFn, comp_def]

lemma join_shift (G : Points V) (a w : PWord V) (z : Space) :
    corr G (a ++ shift z w) =
      G (a.length+w.length) (Fin.append (px a) (fun i => px w i + z)) (Fin.append (pv a) (pv w)) := by
  conv_lhs => rw [← unpack a, moved, join, corr_pack]

omit [AddCommGroup V] [Module ℂ V] in
lemma join_inj (a w : PWord V) (z : Space) (h : Apart (a ++ shift z w)) :
    Injective (Fin.append (px a) (fun i => px w i + z)) := by
  rw [← unpack a, moved, join, apart_pack] at h
  exact h

lemma corr_cont (r : RightAngles o G) (a w : PWord V) (z : Space)
    (h : Apart (a ++ shift z w)) : ContinuousAt (fun y => corr G (a ++ shift y w)) z := by
  have c : Continuous (fun y => Fin.append (px a) (fun i => px w i + y)) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun p => ?_) (fun q => ?_) i
    · simp only [Fin.append_left]; exact continuous_const
    · simp only [Fin.append_right]; fun_prop
  simp only [join_shift]
  exact (diff r (join_inj a w z h) (Fin.append (pv a) (pv w))).continuousAt.tendsto.comp (c.tendsto z)

lemma corr_deriv (r : RightAngles o G) (hd : Derives G d) (μ : Fin 4)
    (a w : PWord V) (s : ℝ) (h : Apart (a ++ shift (s • axis μ) w)) :
    HasDerivAt (fun t : ℝ => corr G (a ++ shift (t • axis μ) w))
      (∑ i : Fin w.length, corr G (a ++ shift (s • axis μ)
        (w.set i (d μ (w.get i).1, (w.get i).2)))) s := by
  have p := deriv_points r hd μ (pv a) (pv w) (px a) _ (join_inj a w (s • axis μ) h)
  have e (i : Fin w.length) : corr G (a ++ shift (s • axis μ)
        (w.set i (d μ (w.get i).1, (w.get i).2))) =
      G (a.length+w.length) (Fin.append (px a) (fun i => px w i + s • axis μ))
        (Fin.append (pv a) (update (pv w) i (d μ (pv w i)))) := by
    conv_lhs => rw [← unpack a, updated, move_pack, join, corr_pack]
  rw [hasDerivAt_iff_tendsto_slope_zero] at p ⊢
  simp only [join_shift, e, add_smul, ← add_assoc]
  simpa only [zero_add, zero_smul, add_zero] using p

end
end TargetReconstruction.Cone.PointModel
