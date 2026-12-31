import TargetReconstruction.Cone.ThinPlan

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function Heat
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {t T : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : S V → H} {X : ℝ → H →L[ℂ] H}
    {ι : Type} [Fintype ι] {U : ι → FWord V}

def vec (v : S V → H) (ht : 0 < t) (h : ∀ i, Slim (t/4) (U i)) :=
  ∑ i, v (atTime ht (h i))

def adjVec (o : Ops V) (v : S V → H) (ht : 0 < t) (h : ∀ i, Slim (t/4) (U i)) :=
  ∑ i, v (atTime ht (slim_mirror o (h i)))

theorem product (r : RightAngles o G) (rep : Gns.Rep (K o G) τ v X)
    (ht : 0 < t) (hT : t ≤ T) {a b : FWord V} (ha : Slim (t/4) a) (hb : Slim (t/4) b) :
    ⟪X ((T-t)/2) (v (atTime ht (slim_mirror o ha))),X ((T-t)/2) (v (atTime ht hb))⟫_ℂ =
      pair G a b T := by
  have hs : 0 ≤ (T-t)/2 := by linarith
  rw [rep.act _ hs,rep.act _ hs,rep.gram]
  have ord := both o (τ ((T-t)/2) (atTime ht (slim_mirror o ha))).2 (τ ((T-t)/2) (atTime ht hb)).2
  simp only [K,pair,later ht hT,mirror_move] at ord ⊢
  refine same_corr ord (List.rel_append ?_ (same _ _))
  rw [fmove, fmove, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact (double r _).imp fun e e' he => ⟨by simp only [he.1], he.2⟩

theorem gram_eq (r : RightAngles o G) (rep : Gns.Rep (K o G) τ v X)
    (ht : 0 < t) (h : ∀ i, Slim (t/4) (U i)) :
    ‖gram o G U t‖ = ‖vec v ht h‖^2 + ‖adjVec o v ht h‖^2 := by
  have e : gram o G U t = ⟪vec v ht h,vec v ht h⟫_ℂ + ⟪adjVec o v ht h,adjVec o v ht h⟫_ℂ := by
    simp only [vec,adjVec,sum_inner,inner_sum,gram,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [rep.gram,K]
      change _ = fcorr G (fmirror o (fmove (back (t/2)) _) ++ fmove (back (t/2)) _)
      rw [mirror_move]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simpa only [sub_self,zero_div,rep.zero,one_apply_eq_self,pair,back] using
        (product r rep ht le_rfl (h j) (slim_mirror o (h i))).symm
  rw [e,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  exact (congrArg norm (show ((‖vec v ht h‖ : ℂ)^2 + (‖adjVec o v ht h‖ : ℂ)^2) =
    ((‖vec v ht h‖^2 + ‖adjVec o v ht h‖^2 : ℝ) : ℂ) by push_cast; rfl)).trans (Complex.norm_of_nonneg (by positivity))

theorem bound (r : RightAngles o G) (rep : Gns.Rep (K o G) τ v X)
    (ht : 0 < t) (hT : t ≤ T) {U : Unit → FWord V} {Y : ι → FWord V}
    (hu : ∀ i, Slim (t/4) (U i)) (hy : ∀ i, Slim (t/4) (Y i)) :
    ‖∑ i, (pair G (U ()) (Y i) T + pair G (Y i) (U ()) T)‖ ≤
      2 * √(‖gram o G U t‖ * ‖gram o G Y t‖) := by
  let Z := X ((T-t)/2)
  have hZ (a : H) : ‖Z a‖ ≤ ‖a‖ := (Z.le_opNorm a).trans (by
    simpa using mul_le_mul_of_nonneg_right (rep.norm ((T-t)/2) (by linarith)) (norm_nonneg a))
  have h (a b : H) : ‖⟪Z a,Z b⟫_ℂ‖ ≤ ‖a‖*‖b‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hZ _) (hZ _) (norm_nonneg _) (norm_nonneg _))
  have e : ∑ i, (pair G (U ()) (Y i) T + pair G (Y i) (U ()) T) =
      ⟪Z (adjVec o v ht hu),Z (vec v ht hy)⟫_ℂ + ⟪Z (adjVec o v ht hy),Z (vec v ht hu)⟫_ℂ := by
    simp only [vec,adjVec,Fintype.sum_unique,map_sum,sum_inner,inner_sum,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => (product r rep ht hT (hu ()) (hy i)).symm)
      (Finset.sum_congr rfl fun i _ => (product r rep ht hT (hy i) (hu ())).symm)
  rw [e,Real.sqrt_mul (norm_nonneg _),two_mul]
  have hv {α : Type} [Fintype α] {W : α → FWord V} (hw : ∀ i, Slim (t/4) (W i)) :
      ‖vec v ht hw‖ ≤ √‖gram o G W t‖ ∧ ‖adjVec o v ht hw‖ ≤ √‖gram o G W t‖ := by
    rw [gram_eq r rep ht hw]
    constructor <;> exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖vec v ht hw‖,sq_nonneg ‖adjVec o v ht hw‖])
  refine (norm_add_le _ _).trans (add_le_add ((h _ _).trans ?_) ((h _ _).trans ?_))
  · exact mul_le_mul (hv hu).2 (hv hy).1 (norm_nonneg _) (by positivity)
  rw [mul_comm]
  exact mul_le_mul (hv hu).1 (hv hy).2 (norm_nonneg _) (by positivity)

/-- Realize both orientations in the same Hilbert space and use contraction between the plates. -/
theorem schwarz (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) J
    (r : RightAngles o G) k (u : Fin k → V) η g (hp : Profiles η g) :
    Schwarz (A o G J) (B o G u η g) (mean G J u η g) := by
  intro R hR t ht T hT
  obtain ⟨H,ng,ip,cs,v,X,rep⟩ := Gns.realize (laws r)
  have hb := bound r rep ht hT (U := plateWord J R t) (Y := thinWord u η g R t)
    (bump_wide_slim pulseBump (wideNode _ _ coreBump outerBump _ hR) ht) (thin_slim hp ht)
  simp only [mean,A,B,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((R:ℝ)^3)⁻¹)).trans (le_of_eq ?_)
  rw [show (R:ℝ)^6 = ((R:ℝ)^3)^2 by ring,← inv_pow _ 2, mul_left_comm ‖gram o G (plateWord J R t) t‖,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {t : ℝ}

theorem filterIntegral {X : Type} [MeasureSpace X] (F : X → ℝ → ℂ) (h : X → ℝ)
    (ht : 0 < t) (hi : ∀ s, t ≤ s → Integrable (fun x => h x • F x s)) (n : ℕ)
    (s : ℝ) (hs : t ≤ s) :
    Integrable (fun x => h x • Times.L t n (F x) s) ∧
    (∫ x, h x • Times.L t n (F x) s) = Times.L t n (fun r => ∫ x, h x • F x r) s := by
  induction n generalizing s with
  | zero => simp [Times.L]
  | succ n ih =>
    obtain ⟨i,e⟩ := ih s hs
    obtain ⟨i',e'⟩ := ih (s+2*t) (by linarith)
    simp only [Times.L,Pi.add_apply,Times.D,smul_add,← smul_div_assoc,smul_sub]
    exact ⟨(hi s hs).add ((i.sub i').div_const (2:ℂ)), by
      erw [integral_add (hi s hs) ((i.sub i').div_const (2:ℂ)),integral_div,integral_sub i i',e,e']⟩

theorem filterSum {ι : Type} [Fintype ι] (F : ι → ℝ → ℂ) (c : ℂ) (n : ℕ) (s : ℝ) :
    Times.L t n (fun r => c * ∑ i, F i r) s = c * ∑ i, Times.L t n (F i) s := by
  induction n generalizing s with
  | zero => simp [Times.L]
  | succ n ih =>
    simp only [Times.L,Pi.add_apply,Times.D,ih,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib]
    ring

theorem filterEq {f g : ℝ → ℂ} (ht : 0 < t) (h : ∀ s, t ≤ s → f s = g s) (n : ℕ)
    (s : ℝ) (hs : t ≤ s) : Times.L t n f s = Times.L t n g s := by
  induction n generalizing s with
  | zero => simp [Times.L]
  | succ n ih =>
    simp only [Times.L,Pi.add_apply,Times.D,h s hs,ih s hs,ih (s+2*t) (by linarith)]

theorem card (R : ℕ) : Fintype.card (Site R) = R^3 := by simp [Site]

theorem normMean {R : ℕ} (hR : 1 ≤ R) (a : Site R → ℂ) (z : ℂ) (b : ℝ)
    (h : ∀ p, ‖a p - z‖ ≤ b) : ‖((R:ℂ)^3)⁻¹ * ∑ p, a p - z‖ ≤ b := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have hr' : (R:ℂ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  rw [show ((R:ℂ)^3)⁻¹ * ∑ p, a p - z = ((R:ℂ)^3)⁻¹ * ∑ p, (a p - z) by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_pow,
      mul_sub,inv_mul_cancel_left₀ (pow_ne_zero _ hr')]]
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun p _ => h p)).trans ?_)
  simp [nsmul_eq_mul]

/-- The same normalized bumps work for all the distances used in the finite difference. -/
theorem lower (V : Type) [AddCommGroup V] [Module ℂ V] (G : Points V) J k (u : Fin k → V) η g f K z
    (hn : Near f z K η g) (hf : Faces G J u f K) (he : Transfer G J u η g) :
    Lower (mean G J u η g) z := by
  obtain ⟨_,_,_,a,ha,hn⟩ := hn
  intro n
  obtain ⟨C,hC,h⟩ := hf n
  refine ⟨C,hC,min a (1/(1+4*((n+1:ℕ):ℝ))),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with R h hR t ht ht'
  obtain ⟨hi,hp,h1,hk⟩ := hn t ht (le_min_iff.mp ht').1
  have hc := h t ht (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (le_min_iff.mp ht').2)
  let F (p : Site R) (s : ℝ) := pair G (plateWord J R t ()) (thinWord u η g R t p) s +
      pair G (thinWord u η g R t p) (plateWord J R t ()) s
  let b := C * R^3 * t^(n+1) + ‖z‖/2
  have hb (p : Site R) : ‖Times.L t (n+1) (F p) t - z‖ ≤ b := by
    let j (x : Config k) := jump G J u R t (move p x)
    obtain ⟨ii,ei⟩ := filterIntegral j (kernel η g t) ht (fun s hs => (he R hR t ht s hs p).1) (n+1) t le_rfl
    rw [filterEq (g := fun s => ∫ x, kernel η g t x • j x s) ht
      (fun s hs => (he R hR t ht s hs p).2.symm) _ _ le_rfl,← ei]
    have ez : (∫ x, kernel η g t x • z) = z := by rw [integral_smul_const,h1,one_smul]
    rw [← ez, ← integral_sub ii (hi.smul_const _)]
    refine (norm_integral_le_of_norm_le (hi.mul_const b) (Eventually.of_forall ?_)).trans (by rw [integral_mul_const,h1,one_mul])
    intro x
    by_cases hx : kernel η g t x = 0
    · simp [hx]
    obtain ⟨hK,htx,hz⟩ := hk x hx
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp x)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans
      (add_le_add (hc p x hK htx) hz)) (hp x)
  have hm := normMean hR _ z b hb
  rw [← filterSum F] at hm
  change ‖Times.L t (n+1) (mean G J u η g R t) t - z‖ ≤ _ at hm
  dsimp [b] at hm
  linarith [norm_sub_norm_le z (Times.L t (n+1) (mean G J u η g R t) t),
    norm_sub_rev z (Times.L t (n+1) (mean G J u η g R t) t)]

end
end TargetReconstruction.Cone.Thin

namespace TargetReconstruction.Cone.Thin
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff
noncomputable section

theorem rates {X : ℝ} (hX : 1 ≤ X) (i j : ℕ) (m : ℕ) (hm : m = i+j+2) :
    X^2 * ((X^m / X⁻¹^i + (X^m)^6 * X⁻¹^(6*m+1)) *
    (((X^m)^3)⁻¹ / X⁻¹^j + X⁻¹^(6*m+1))) ≤ 4 ∧
    X * ((X^m)^3 * X⁻¹^(6*m+1)) ≤ 1 := by
  have hx : 0 < X := by linarith
  have pos (n : ℕ) := pow_pos hx n
  have le (a b : ℕ) (hab : a ≤ b) := pow_le_pow_right₀ hX hab
  have h1 : X^m / X⁻¹^i + (X^m)^6 * X⁻¹^(6*m+1) ≤ 2 * X^(m+i) := by
    rw [div_eq_mul_inv,inv_pow,inv_inv,← pow_add,← pow_mul,inv_pow, two_mul]
    gcongr
    rw [← div_eq_mul_inv,div_le_iff₀ (pos _),← pow_add]
    exact le _ _ (by omega)
  have h2 : ((X^m)^3)⁻¹ / X⁻¹^j + X⁻¹^(6*m+1) ≤ 2 * (X^j / X^(m*3)) := by
    rw [div_eq_mul_inv,inv_pow,inv_inv,← pow_mul,inv_mul_eq_div, two_mul,inv_pow]
    gcongr
    rw [← one_div,div_le_div_iff₀ (pos _) (pos _),one_mul,← pow_add]
    exact le _ _ (by omega)
  constructor
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity : 0 ≤ X^2)).trans ?_
    rw [show X^2 * (2 * X^(m+i) * (2 * (X^j / X^(m*3)))) =
      4 * (X^2 * X^(m+i) * X^j) / X^(m*3) by ring,
      div_le_iff₀ (pos _),← pow_add,← pow_add]
    exact mul_le_mul_of_nonneg_left (le _ _ (by omega)) (by norm_num)
  rw [← pow_mul,inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (pos _),one_mul,
    ← pow_succ']
  exact le _ _ (by omega)

/-- Use the integer subsequence R = N^m and t = 1/N, choosing m before the order of cancellation. -/
theorem decay (a b m : ℕ → ℝ → ℝ → ℂ) (z : ℂ) (ha : Small a 1 6) (hb : Small b (-3) 0)
    (hs : Schwarz a b m) (hl : Lower m z) : z = 0 := by
  obtain ⟨i,ha⟩ := ha
  obtain ⟨j,hb⟩ := hb
  let d := i+j+2
  let n := 6*d
  obtain ⟨A,r,hr,ha⟩ := ha (n+1)
  obtain ⟨B,s,hs',hb⟩ := hb (n+1)
  obtain ⟨C,hC,q,hq,h⟩ := hl n
  obtain ⟨R₀,hR⟩ := eventually_atTop.1 h
  by_contra hz
  let L := ((n+1:ℕ):ℝ) * (2 * √(|A| * |B| * 4)) + C
  have hp := half_pos (norm_pos_iff.mpr hz)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max (max (1:ℝ) R₀) (max r⁻¹ s⁻¹)) (max q⁻¹ (L / (‖z‖/2))))
  simp only [max_lt_iff] at hN
  let X : ℝ := N
  have hX : 1 ≤ X := hN.1.1.1.le
  have hx : 0 < X := by linarith
  have nn : 1 ≤ N := by unfold X at hX; exact_mod_cast hX
  let R := N^d
  have hNR : N ≤ R := Nat.le_self_pow (by unfold d; omega) N
  have hR0 : R₀ ≤ R := le_trans (by exact_mod_cast hN.1.1.2.le : R₀ ≤ N) hNR
  have hR1 := nn.trans hNR
  have ht := inv_pos.mpr hx
  have sm (y : ℝ) (hy : 0 < y) (e : y⁻¹ < X) : X⁻¹ ≤ y := by
    simpa using (one_div_le_one_div_of_le (inv_pos.mpr hy) e.le)
  have h1 := ha R hR1 _ ht (sm _ hr hN.1.2.1)
  have h2 := hb R hR1 _ ht (sm _ hs' hN.1.2.2)
  have h3 := hR R hR0 _ ht (sm _ hq hN.2.1)
  have er : (R:ℝ) = X^d := by simp [R,X]
  rw [er,zpow_one,show (X^d)^(6:ℤ) = (X^d)^6 from zpow_natCast _ 6] at h1
  rw [er,show (X^d)^(-3:ℤ) = ((X^d)^3)⁻¹ by rw [zpow_neg]; rfl,zpow_zero,one_mul] at h2
  let a' := ‖a R X⁻¹ X⁻¹‖
  let b' := ‖b R X⁻¹ X⁻¹‖
  obtain ⟨ra,rb⟩ := rates hX i j d rfl
  have hab : X^2 * (a' * b') ≤ |A| * |B| * 4 := by
    have h1' := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
    have h2' := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h1' h2' (norm_nonneg _) (by positivity)) (sq_nonneg X)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ra (by positivity : 0 ≤ |A| * |B|))
    unfold n
    ring
  have ht' : X * √(a' * b') ≤ √(|A| * |B| * 4) := by
    simpa [Real.sqrt_mul (sq_nonneg X),Real.sqrt_sq hx.le] using Real.sqrt_le_sqrt hab
  have hh := Times.norm_L X⁻¹ (n+1) (m R X⁻¹) (M := 2*√(a'*b')) (by positivity) X⁻¹
    (fun l _ => hs R hR1 _ ht _ (le_add_of_nonneg_right (by positivity)))
  rw [er] at h3
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left hh _)) hx.le
  have h5 : L < X * (‖z‖/2) := (div_lt_iff₀ hp).mp hN.2.2
  unfold L at h5
  change X * ((X^d)^3 * X⁻¹^(n+1)) ≤ 1 at rb
  linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) (n+1)),mul_le_mul_of_nonneg_left rb hC]

end
end TargetReconstruction.Cone.Thin
