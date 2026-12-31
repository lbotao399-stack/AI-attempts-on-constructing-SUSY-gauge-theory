import TargetReconstruction.Cone.WordPlan
import TargetReconstruction.Cone.ModelDeriv

namespace TargetReconstruction.Cone.WordEstimate
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {k R : ℕ} {u : Fin k → V} {η : Fin k → ℝ → ℝ} {g : Fin k → (Fin 3 → ℝ) → ℝ}
  {t T : ℝ}

abbrev Config (k : ℕ) := Fin k → Space
abbrev X (k : ℕ) := Config k × Config k
abbrev Spatial := Fin 3 → ℝ

def box (g : Fin k → Spatial → ℝ) : Set (Config k) :=
  Set.univ.pi fun i => {x : Space | |x 3| ≤ 1 ∧ (fun j : Fin 3 => x j.castSucc) ∈ tsupport (g i)}

def wt (η : Fin k → ℝ → ℝ) (g : Fin k → Spatial → ℝ) (t : ℝ) (x : Config k) :=
  ∏ i, plate (η i) t (g i) (x i)

def size (η : Fin k → ℝ → ℝ) (g : Fin k → Spatial → ℝ) : ℝ :=
  ∏ i, (∫ s, ‖η i s‖) * (∫ x, ‖g i x‖)

lemma compact (h : Profiles η g) : IsCompact (box g) := by
  refine isCompact_univ_pi fun i => ?_
  obtain ⟨b,hb⟩ := (h.1 i).2.2.isCompact.isBounded.subset_closedBall 0
  refine ((isCompact_closedBall (0 : Fin 4 → ℝ) (max 1 |b|)).image
    (PiLp.continuous_toLp 2 _)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le (by fun_prop : Continuous fun x : Space => |x 3|) continuous_const).inter
      ((isClosed_tsupport _).preimage (by fun_prop : Continuous fun x : Space => fun j : Fin 3 => x j.castSucc))
  · intro x hx
    refine ⟨x.ofLp, ?_, rfl⟩
    have h' := hb hx.2
    rw [mem_closedBall_zero_iff] at h' ⊢
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (abs_nonneg b))).2 fun i => ?_
    refine Fin.lastCases ?_ (fun l => ?_) i
    · exact le_max_of_le_left (by rw [Real.norm_eq_abs]; exact hx.1)
    · exact le_max_of_le_right (((norm_le_pi_norm _ l).trans h').trans (le_abs_self b))

lemma inj (h : Profiles η g) {x : Config k} (hx : x ∈ box g) : Injective x := by
  intro i j e
  by_contra ne
  have a := (hx i trivial).2
  rw [e] at a
  exact Set.disjoint_left.mp (h.2.2 i j ne) a (hx j trivial).2

lemma mem (h : Profiles η g) (ht : 0 < t) (h1 : t ≤ 1) {x : Config k} (hx : wt η g t x ≠ 0) :
    x ∈ box g := by
  intro i _
  obtain ⟨a,b⟩ := (plate_smooth (h.1 i).1 (h.1 i).2 ht).2.2 (x i)
    (subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)))
  exact ⟨by linarith [small_time (h.1 i).1 ht a], b⟩

lemma smooth_wt (h : Profiles η g) (ht : 0 < t) : ContDiff ℝ ∞ (wt η g t) := by
  apply contDiff_prod (f := fun i (x : Config k) => plate (η i) t (g i) (x i))
  exact fun i _ => (plate_smooth (h.1 i).1 (h.1 i).2 ht).1.comp (by fun_prop)

lemma plate_norm (η : ℝ → ℝ) (g : Spatial → ℝ) (ht : 0 < t) :
    (∫ x, ‖plate η t g x‖) = (∫ s, ‖η s‖) * (∫ x, ‖g x‖) := by
  have e := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖η x‖) ht.le
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at e
  have a : (∫ s, ‖t⁻¹ * η (s/t)‖) = ∫ s, ‖η s‖ := by
    simp only [div_eq_inv_mul, norm_mul, Real.norm_eq_abs (t⁻¹),
      abs_of_pos (inv_pos.mpr ht), integral_const_mul]
    rw [e, inv_mul_cancel_left₀ ht.ne']
  rw [← a, ← integral_prod_mul, ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm.integral_comp',
    ← (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change ‖plate η t g (WithLp.toLp 2 ((Fin.last 3).insertNth z.1 z.2))‖ = _
  have eq : (fun i : Fin 3 => ((Fin.last 3).insertNth z.1 z.2 : Fin 4 → ℝ) i.castSucc) = z.2 := by
    funext i
    simpa only [Fin.succAbove_last] using
      (Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) (Fin.last 3) z.1 z.2 i)
  simp only [plate, eq, show (3 : Fin 4) = Fin.last 3 from rfl,
    Fin.insertNth_apply_same, Complex.norm_real, norm_mul]

lemma wt_norm (η : Fin k → ℝ → ℝ) (g : Fin k → Spatial → ℝ) (ht : 0 < t) :
    (∫ x, ‖wt η g t x‖) = size η g := by
  simp only [wt, norm_prod]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => Space)
    (fun i x => ‖plate (η i) t (g i) x‖)]
  simp only [size, plate_norm _ _ ht]

variable {K L : Set (Config k)} {N : ℕ} {d : Fin 4 → V →ₗ[ℂ] V}

def join (z : X k) (a : Space) : Config (k+k) := Fin.append z.1 fun i => z.2 i + a

def ApartAt (K L : Set (Config k)) (N : ℕ) :=
  ∀ z ∈ K ×ˢ L, ∀ a : Space, (N:ℝ) ≤ ‖a‖ → Injective (join z a)

lemma clearance (hK : IsCompact K) (hL : IsCompact L) (iK : ∀ x ∈ K, Injective x)
    (iL : ∀ y ∈ L, Injective y) : ∃ N : ℕ, ApartAt K L N := by
  obtain ⟨A,hA⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨B,hB⟩ := hL.isBounded.subset_closedBall 0
  obtain ⟨N,hN⟩ := exists_nat_gt (A+B)
  refine ⟨N, fun z hz a ha => Fin.append_injective_iff.mpr ⟨iK _ hz.1, fun i j e =>
    iL _ hz.2 (add_right_cancel e), fun i j e => ?_⟩⟩
  have x := (norm_le_pi_norm z.1 i).trans (mem_closedBall_zero_iff.mp (hA hz.1))
  have y := (norm_le_pi_norm z.2 j).trans (mem_closedBall_zero_iff.mp (hB hz.2))
  have eq : a = z.1 i - z.2 j := by rw [e]; abel
  rw [eq] at ha
  exact hN.not_ge (ha.trans ((norm_sub_le _ _).trans (add_le_add x y)))

/-- Compactness fills the interval between the separation threshold and the far bound. -/
lemma uniform (r : RightAngles o G) (far : FarBounded G)
    (hK : IsCompact K) (hL : IsCompact L) (iK : ∀ x ∈ K, Injective x) (iL : ∀ y ∈ L, Injective y)
    (sep : ApartAt K L N) (u v : Fin k → V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K ×ˢ L, ∀ a : Space, (N:ℝ) ≤ ‖a‖ →
      ‖G _ (join z a) (Fin.append u v)‖ ≤ C := by
  obtain ⟨B,R,b⟩ := far k k u v K L hK hL iK iL
  let S := Metric.closedBall (0 : Space) R ∩ {a | (N:ℝ) ≤ ‖a‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hj : Continuous (fun p : X k × Space => join p.1 p.2) := by
    refine continuous_pi fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [join, Fin.append_left]; fun_prop
    · simp only [join, Fin.append_right]; fun_prop
  obtain ⟨D,hD⟩ := ((hK.prod hL).prod hS).exists_bound_of_continuousOn
    ((r.smooth _ (Fin.append u v)).continuousOn.comp hj.continuousOn
      (fun p hp => sep p.1 hp.1 _ hp.2.2))
  refine ⟨max |B| D, le_max_of_le_left (abs_nonneg _), fun z hz a ha => ?_⟩
  rcases le_total R ‖a‖ with h | h
  · exact le_max_of_le_left ((b _ hz.1 _ hz.2 _ h).trans (le_abs_self _))
  · exact le_max_of_le_right (hD (z,a) ⟨hz, mem_closedBall_zero_iff.mpr h, ha⟩)

def arg (a : Space) (s : ℝ) := a + s • axis 3
def Away (N : ℕ) (a : Space) := ∀ s : ℝ, (N:ℝ) ≤ ‖arg a s‖
def kernel (G : Points V) (u v : Fin k → V) (w : X k → ℂ) (a : Space) (s : ℝ) (z : X k) :=
  w z * G _ (join z (arg a s)) (Fin.append u v)

def avg (G : Points V) (u v : Fin k → V) (w : X k → ℂ) (a : Space) (s : ℝ) :=
  ∫ z, kernel G u v w a s z

def Weight (K L : Set (Config k)) (M : ℝ) (w : X k → ℂ) :=
  ContDiff ℝ ∞ w ∧ support w ⊆ K ×ˢ L ∧ (∫ z, ‖w z‖) = M

def step (d : Fin 4 → V →ₗ[ℂ] V) (v : Fin k → V) (i : Fin k) := update v i (d 3 (v i))

variable {a : Space} {M : ℝ} {w : X k → ℂ}

lemma smooth_kernel (r : RightAngles o G) (sep : ApartAt K L N) (hw : Weight K L M w) (ha : Away N a)
    (u v : Fin k → V) (s : ℝ) (z : X k) (hz : z ∈ K ×ˢ L) :
    ContDiffAt ℝ 1 (uncurry (kernel G u v w a)) (s,z) := by
  have c : ContDiff ℝ 1 (fun p : ℝ × X k => join p.2 (arg a p.1)) := by
    refine contDiff_pi.mpr fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [join, Fin.append_left]; fun_prop
    · simp only [join, Fin.append_right,arg]; fun_prop
  have h := (r.smooth _ (Fin.append u v)).contDiffAt (PointModel.open_inj (sep z hz _ (ha s)))
  have hc : ContDiffAt ℝ 1 (fun p : ℝ × X k => G _ (join p.2 (arg a p.1)) (Fin.append u v)) (s,z) :=
    (h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp (g := fun x => G _ x (Fin.append u v)) (s,z) c.contDiffAt
  exact ((hw.1.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp contDiff_snd).contDiffAt.mul hc

lemma kernel_deriv (r : RightAngles o G) (hd : Derives G d)
    (sep : ApartAt K L N) (ha : Away N a) (u v : Fin k → V) (w : X k → ℂ)
    (s : ℝ) (z : X k) (hz : z ∈ K ×ˢ L) :
    HasDerivAt (fun t => kernel G u v w a t z) (∑ i, kernel G u (step d v i) w a s z) s := by
  have h := (PointModel.deriv_points r hd 3 u v z.1 (fun i => z.2 i + arg a s)
    (sep z hz _ (ha s))).const_mul (w z)
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simp only [kernel,join,arg,step,add_smul,← add_assoc,← Finset.mul_sum]
  simpa only [zero_add,zero_smul,add_zero,arg,← add_assoc] using h

lemma avg_deriv (r : RightAngles o G) (hd : Derives G d)
    (hK : IsCompact K) (hL : IsCompact L)
    (sep : ApartAt K L N) (hw : Weight K L M w) (ha : Away N a)
    (u v : Fin k → V) (s : ℝ) :
    HasDerivAt (avg G u v w a) (∑ i, avg G u (step d v i) w a s) s := by
  have e (v : Fin k → V) : avg G u v w a = fun t => ∫ z in K ×ˢ L, kernel G u v w a t z := by
    funext t
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [kernel, show w z = 0 from not_ne_iff.mp fun he => hz (hw.2.1 he)]).symm
  simp only [e]
  have cd := smooth_kernel r sep hw ha u
  letI : IsFiniteMeasureOnCompacts (volume : Measure (X k)) := by
    change IsFiniteMeasureOnCompacts ((volume : Measure (Config k)).prod (volume : Measure (Config k)))
    exact Measure.prod.instIsFiniteMeasureOnCompacts _ _
  have hi (i : Fin k) : IntegrableOn (kernel G u (step d v i) w a s) (K ×ˢ L) := by
    have hc : ContinuousOn (kernel G u (step d v i) w a s) (K ×ˢ L) := fun z hz =>
      ((cd (step d v i) s z hz).continuousAt.comp (f := fun z => (s,z)) (by fun_prop)).continuousWithinAt
    exact hc.integrableOn_compact (μ := (volume : Measure (X k))) (hK.prod hL)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (Smearing.deriv_integral (ν := volume) (hK.prod hL) s (cd v s)).congr_deriv ?_
  apply setIntegral_congr_fun (hK.prod hL).measurableSet
  intro z hz
  exact (kernel_deriv r hd sep ha u v w s z hz).deriv

lemma smooth_avg (r : RightAngles o G) (hd : Derives G d)
    (hK : IsCompact K) (hL : IsCompact L)
    (sep : ApartAt K L N) (hw : Weight K L M w) (ha : Away N a)
    (u v : Fin k → V) : ContDiff ℝ ∞ (avg G u v w a) := by
  have h := avg_deriv r hd hK hL sep hw ha u
  apply contDiff_infty.mpr
  intro n
  induction n generalizing v with
  | zero =>
    exact contDiff_zero.mpr (Differentiable.continuous (𝕜 := ℝ) fun s => (h v s).differentiableAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (h v s).differentiableAt, by simp, ?_⟩
    rw [show deriv (avg G u v w a) = _ from funext fun s => (h v s).deriv]
    exact ContDiff.sum fun i _ => ih _

/-- A time derivative is a sum over the possible positions of a derivative label. -/
lemma bounds (r : RightAngles o G) (hd : Derives G d) (far : FarBounded G)
    (hK : IsCompact K) (hL : IsCompact L) (iK : ∀ x ∈ K, Injective x) (iL : ∀ y ∈ L, Injective y)
    (sep : ApartAt K L N) (u v : Fin k → V) (M : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, Weight K L M w → ∀ a, Away N a → ∀ s,
      ‖iteratedDeriv n (avg G u v w a) s‖ ≤ C := by
  induction n generalizing v with
  | zero =>
    obtain ⟨B,hB,b⟩ := uniform r far hK hL iK iL sep u v
    refine ⟨B*|M|,by positivity,fun w hw a ha s => ?_⟩
    rw [iteratedDeriv_zero]
    have hi := hw.1.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hK.prod hL) hw.2.1) (μ := volume)
    apply le_trans (b := B*M) _ (mul_le_mul_of_nonneg_left (le_abs_self _) hB)
    rw [← hw.2.2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul B) (Eventually.of_forall fun z => ?_)
    by_cases hz : w z = 0
    · simp [kernel,hz]
    rw [kernel,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (b z (hw.2.1 hz) _ (ha s)) (norm_nonneg _)
  | succ n ih =>
    choose C hC b using fun i => ih (step d v i)
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i),fun w hw a ha s => ?_⟩
    let f := fun i => avg G u (step d v i) w a
    have e : deriv (avg G u v w a) = fun t => ∑ i, f i t :=
      funext fun t => (avg_deriv r hd hK hL sep hw ha u v t).deriv
    have c (i) : ContDiff ℝ ∞ (f i) := smooth_avg r hd hK hL sep hw ha _ _
    rw [iteratedDeriv_succ', e, iteratedDeriv_fun_sum (f := f) (fun i _ => (c i).contDiffAt.of_le (order n))]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => b i w hw a ha s)

end
end TargetReconstruction.Cone.WordEstimate
