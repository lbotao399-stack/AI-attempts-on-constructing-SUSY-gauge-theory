import TargetReconstruction.Cone.CurrentJump
import TargetReconstruction.Cone.CurrentSpace

/-! N9. Exchange of the two fields, the two power bounds and the current estimate. -/

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}
    {η : ℝ → ℝ} {b φ : Profile} {v u : V} {t T : ℝ}

theorem two_swap (W : WordsNode) (H : RightAngles o G) (hv : o.par v = -v)
    {x y : Space} (h : x ≠ y) :
    two G (o.star v) v y x = -two G v (o.star v) x y := by
  have ha : o.par (Words.adj o v) = -Words.adj o v := by
    rw [← Words.adjPar,hv,map_neg]
  have he := (W V o G H).2.2.2 [] [(v,x)] [(Words.adj o v,y)] [] _ _
    (by simp [Apart,places,h]) (one_odd hv _) (one_odd ha _)
  simp only [List.nil_append,List.append_nil,List.cons_append,corr_two, and_self, if_true, neg_one_mul] at he
  rw [← two_congr (Words.adjEq H v) (null_self G v) h.symm,
    ← two_congr (null_self G v) (Words.adjEq H v) h, he]

theorem sep_ne (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ |T|) {a c : E} {x y : Space}
    (hx : left η t T b a x ≠ 0) (hy : right η t T b c y ≠ 0) : x ≠ y := by
  intro e
  have h := separate hη ht hT hx hy
  rw [e,sub_self,abs_zero] at h
  linarith

theorem reverse_pair (W : WordsNode) (H : RightAngles o G) (hv : o.par v = -v)
    (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ |T|) (b : Profile) (a c : E) :
    pair G (o.star v) v (right η t T b c) (left η t T b a) =
      -pair G v (o.star v) (left η t T b a) (right η t T b c) := by
  rw [pair,pair,Measure.volume_eq_prod,← integral_prod_swap,← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  by_cases hx : left η t T b a p.1 = 0
  · simp [hx]
  by_cases hy : right η t T b c p.2 = 0
  · simp [hy]
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [two_swap W H hv (sep_ne hη ht hT hx hy),smul_neg,mul_comm]

theorem double_pair (H : RightAngles o G) (v : V) (hη : TimeBump η)
    (ht : 0 < t) (hT : t ≤ |T|) (b : Profile) (a c : E) :
    pair G (o.star (o.star v)) (o.star v) (left η t T b a) (right η t T b c) =
      pair G v (o.star v) (left η t T b a) (right η t T b c) := by
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hx : left η t T b a p.1 = 0
  · simp [hx]
  by_cases hy : right η t T b c p.2 = 0
  · simp [hy]
  dsimp only
  rw [two_congr (H.star_star v) (null_self G _) (sep_ne hη ht hT hx hy)]

end
end TargetReconstruction.Cone.Current

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

open scoped ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}
    {η : ℝ → ℝ} {b φ : Profile} {v u : V} {t T : ℝ}

def one (v : V) (η : ℝ → ℝ) (t : ℝ) (b : Profile) : FWord V := [(v,plate η t b)]

def rev (η : ℝ → ℝ) (s : ℝ) := η (-s)

theorem rev_bump (h : TimeBump η) : TimeBump (rev η) := by
  refine ⟨bump_neg h.1,fun s hs => ?_⟩
  have he : tsupport (rev η) ⊆ (fun s => -s) ⁻¹' tsupport η :=
    closure_minimal (fun x hx => subset_tsupport η hx) ((isClosed_tsupport η).preimage continuous_neg)
  simpa using h.2 (-s) (he hs)

theorem rev_one (o : Ops V) (v : V) (η : ℝ → ℝ) (t : ℝ) (b : Profile) :
    fmirror o (one v η t b) = one (o.star v) (rev η) t b := by
  have flipS (p : Space) : spatial (flip p) = spatial p := by
    funext i
    have hi : i.castSucc ≠ (3:Fin 4) := Fin.castSucc_ne_last _
    simp [spatial,Words.flip_coord,hi]
  have eq : (fun x => conj (plate η t b (flip x))) = plate (rev η) t b := by
    funext x
    change conj ((t⁻¹ * η (flip x 3 / t) * b (spatial (flip x)) : ℝ) : ℂ) = _
    rw [conj_ofReal,flipS,Words.flip_coord,if_pos rfl,neg_div]
    rfl
  simp only [one,fmirror,List.map_cons,List.map_nil,List.reverse_singleton,eq]

omit [AddCommGroup V] [Module ℂ V] in
theorem move_left (v : V) (η : ℝ → ℝ) (t T : ℝ) (b : Profile) {p : Space} (hp : p 3 = T/2) :
    fmove p (one v η t b) = [(v,fun x => (left η t T b (spatial p) x : ℂ))] := by
  have he : (fun x => plate η t b (x-p)) = fun x => (left η t T b (spatial p) x : ℂ) := by
    funext x
    simp only [plate,PiLp.sub_apply,hp]
    rfl
  simp only [one,fmove,List.map_cons,List.map_nil,he]

omit [AddCommGroup V] [Module ℂ V] in
theorem move_right (v : V) (η : ℝ → ℝ) (t T : ℝ) (b : Profile) {p : Space} (hp : p 3 = -(T/2)) :
    fmove p (one v (rev η) t b) = [(v,fun x => (right η t T b (spatial p) x : ℂ))] := by
  have he : (fun x => plate (rev η) t b (x-p)) = fun x => (right η t T b (spatial p) x : ℂ) := by
    funext x
    simp only [plate,PiLp.sub_apply,hp,sub_neg_eq_add,rev]
    rw [← neg_div]
    rfl
  simp only [one,fmove,List.map_cons,List.map_nil,he]

theorem spatial_axis (s : ℝ) : spatial (s • axis 3) = 0 := by
  funext i
  have hi : i.castSucc ≠ (3:Fin 4) := Fin.castSucc_ne_last _
  simp [spatial,axis,hi]

def prodOne (o : Ops V) (G : Points V) (v : V) (η : ℝ → ℝ) (t T : ℝ) (b : Profile) (a : E) :=
  fcorr G (fmove ((T/2) • axis 3) (fmirror o (one v η t b)) ++
    fmove (pt 0 a - (T/2) • axis 3) (one v η t b))

theorem spat_shift (s : ℝ) (a : E) : spatial (pt 0 a - s • axis 3) = a := by
  change spatial (pt 0 a) - spatial (s • axis 3) = _
  rw [spatial_axis,space_pt,sub_zero]

theorem prod_neg (W : WordsNode) (H : RightAngles o G) (hv : o.par v = -v)
    (hη : TimeBump η) (hb : Bump b) (ht : 0 < t) (hT : t ≤ T) (a : E) :
    prodOne o G v η t T b a =
    -avg (rho η t) (slice (field G v (o.star v)) (tr a (auto b))) (-T) := by
  rw [prodOne,rev_one,move_right _ _ _ (-T) _ (p := (T/2) • axis 3) (by simp [axis,neg_div]),
    move_left _ _ _ (-T) _ (p := pt 0 a - (T/2) • axis 3) (by simp [axis,neg_div]),
    spatial_axis,spat_shift,List.singleton_append,fcorr_pair,reverse_pair W H hv hη ht (both hT).2,
    pair_eq H _ _ hη hb ht (both hT).2,sub_zero]

theorem prod_pos (H : RightAngles o G) (v : V)
    (hη : TimeBump η) (hb : Bump b) (ht : 0 < t) (hT : t ≤ T) (a : E) :
    prodOne o G (o.star v) (rev η) t T b (-a) =
    avg (rho η t) (slice (field G v (o.star v)) (tr a (auto b))) T := by
  have rr : rev (rev η) = η := by ext; simp [rev]
  rw [prodOne,rev_one,rr,move_left _ _ _ T _ (p := (T/2) • axis 3) (by simp [axis]),
    move_right _ _ _ T _ (p := pt 0 (-a) - (T/2) • axis 3) (by simp [axis]),
    spatial_axis,spat_shift,List.singleton_append,fcorr_pair,double_pair H v hη ht (both hT).1,
    pair_eq H _ _ hη hb ht (both hT).1,zero_sub,neg_neg]

theorem gram_eq (W : WordsNode) (H : RightAngles o G) (hv : o.par v = -v)
    (hη : TimeBump η) (hb : Bump b) (ht : 0 < t) (hT : t ≤ T) :
    gram o G (fun _ : Unit => one v η t b) T =
      diff (rho η t) (slice (field G v (o.star v)) (auto b)) T := by
  have ep : pt 0 0 = 0 := ext_sp (time_pt ..) (space_pt ..)
  have neg := prod_neg W H hv hη hb ht hT 0
  have e : tr 0 (auto b) = auto b := by ext; simp [tr]
  rw [prodOne,ep,zero_sub,e] at neg
  simp only [gram,Fintype.sum_unique]
  rw [neg,rev_one, move_left _ _ _ T _ (p := (T/2) • axis 3) (by simp [axis]),
    move_right _ _ _ T _ (p := -((T/2) • axis 3)) (by simp [axis]),spatial_axis,
    show spatial (-((T/2) • axis 3)) = 0 by rw [← neg_smul,spatial_axis],
    List.singleton_append,fcorr_pair,pair_eq H _ _ hη hb ht (both hT).1,sub_zero,e,diff]
  abel

theorem auto_zero (b : Profile) : auto b 0 = ∫ x, b x ^ 2 := by
  rw [auto,cv,convolution_mul]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  simp [sq]

/-- In relative coordinates the two plate orders give the difference at opposite times. -/
theorem reduce (W : WordsNode) (H : RightAngles o G) (h : Flows o G d J D)
    (hη : TimeBump η) (hb : Bump b) (hφ : Bump φ) : Reduce o G J D η b φ := by
  intro R hR t T ht hT
  change gram o G (fun _ : Unit => one (J 3) η t (wide b φ R)) T - _ = _
  rw [gram_eq W H (h.odd 3) hη (wideNode _ _ hb hφ R hR) ht hT, Scores,residual,
    auto_zero, rho_mass hη ht, Complex.real_smul, mass,mul_comm ((∫ s, η s)^2)]

theorem pow_one (P : PowerNode) (H : RightAngles o G) (v : V) (hη : TimeBump η) (hb : Bump b) :
    ∃ (K : ℕ) (C : ℝ), ∀ t, 0 < t → t ≤ 1 → ∀ T, t ≤ T → ∀ a,
      ‖prodOne o G v η t T b a‖ ≤ C / t^K := by
  have hl : Layers (fun _ : Fin 1 => η) (fun _ => b) :=
    ⟨fun _ => ⟨hη,hb⟩,fun i j hij => (lt_irrefl _ ((Subsingleton.elim i j) ▸ hij)).elim⟩
  obtain ⟨K,C,hC⟩ := P V o G H 1 (fun _ => v) _ _ hl
  refine ⟨K,C,fun t ht ht' T hT a => ?_⟩
  simpa only [scaled,List.ofFn_succ,List.ofFn_zero,prodOne,one] using
    hC t ht ht' T hT (pt 0 a) (time_pt ..)

/-- Apply the one-field bound to the current and to its adjoint with reversed profile. -/
theorem localBound (W : WordsNode) (P : PowerNode) (H : RightAngles o G) (hv : o.par v = -v)
    (hη : TimeBump η) (hb : Bump b) : LocalBound (field G v (o.star v)) η b := by
  obtain ⟨K,C,hC⟩ := pow_one P H v hη hb
  obtain ⟨L,A,hA⟩ := pow_one P H (o.star v) (rev_bump hη) hb
  refine ⟨max K L, |A| + |C|, fun t T ht ht' hT a => ?_⟩
  have ha := hA t ht ht' T hT (-a)
  have hc := hC t ht ht' T hT a
  rw [prod_pos H v hη hb ht hT] at ha
  rw [prod_neg W H hv hη hb ht hT,norm_neg] at hc
  rw [diff,add_div]
  refine (norm_sub_le _ _).trans (add_le_add (ha.trans ?_) (hc.trans ?_))
  · exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_of_le_one ht.le ht' (le_max_right _ _)))
  · exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_of_le_one ht.le ht' (le_max_left _ _)))

end
end TargetReconstruction.Cone.Current

namespace TargetReconstruction.Cone
open Current

/-- The two smeared currents give the flux, an odd smooth part and an error of order R. -/
theorem current_of (W : WordsNode) (P : PowerNode) : CurrentNode := by
  intro V _ _ o G d J D H hd hf h η b φ hη hb hφ
  have loc := localBound W P H (h.odd 3) hη hb
  exact assemble hb (reduce W H h hη hb hφ) (Current.split hb hφ)
    (error (off H _ _) hη hb _ loc) (jump H hd h hη)
    (tail H hd hf _ _) (average hη) (linear (off H _ _) hη _)

end TargetReconstruction.Cone
