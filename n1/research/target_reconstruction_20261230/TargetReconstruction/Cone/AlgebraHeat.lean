import TargetReconstruction.Cone.Nodes

/-! # Heat flow and quadratic forms for the forward cone

We use the real part of the scalar product throughout. All operators preserve the
given space. Differentiation only acts on heat orbits of fixed vectors.
-/

namespace TargetReconstruction.Cone.Algebra
open Set Filter
open scoped InnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure HeatData (h : Module.End ℝ E) (T : ℝ → Module.End ℝ E) : Prop where
  sym : h.IsSymmetric
  zero : T 0 = 1
  add : ∀ s ≥ 0, ∀ t ≥ 0, T (s+t) = T s * T t
  comm : ∀ s ≥ 0, ∀ x, T s (h x) = h (T s x)
  contract : ∀ s ≥ 0, ∀ x, ‖T s x‖ ≤ ‖x‖
  deriv : ∀ x, ∀ s ≥ 0, HasDerivWithinAt (fun t => T t x) (-(h (T s x))) (Ici s) s

variable {h : Module.End ℝ E} {T : ℝ → Module.End ℝ E}

theorem HeatData.cont (F : HeatData h T) (x : E) : ContinuousOn (fun t => T t x) (Ici 0) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hd, H⟩ := Metric.continuousWithinAt_iff.mp
    (F.deriv x 0 le_rfl).continuousWithinAt ε hε
  refine ⟨δ, hd, fun t ht hts => ?_⟩
  have aux (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hdist : dist b a < δ) :
      dist (T b x) (T a x) < ε := by
    have hn := sub_nonneg.mpr hab
    rw [Real.dist_eq] at hdist
    have e := H (show b-a ∈ Ici (0:ℝ) from hn) (by simpa [Real.dist_eq] using hdist)
    simp only [dist_eq_norm, F.zero, Module.End.one_apply] at e
    have eq : T b = T a * T (b-a) := by rw [← F.add a ha _ hn, add_sub_cancel]
    rw [dist_eq_norm, eq, Module.End.mul_apply, ← map_sub]
    exact (F.contract _ ha _).trans_lt e
  rcases le_total s t with hst|hst
  · exact aux s t hs hst hts
  · rw [dist_comm]
    exact aux t s ht hst (by rwa [dist_comm])

theorem HeatData.pair (F : HeatData h T) (x y : E) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => ⟪T t x, T t y⟫_ℝ) (-2 * ⟪h (T s x), T s y⟫_ℝ) (Ici s) s := by
  apply ((F.deriv x s hs).inner ℝ (F.deriv y s hs)).congr_deriv
  rw [inner_neg_right, inner_neg_left, F.sym]
  ring

theorem slope {f d : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ s ≥ 0, HasDerivWithinAt f (d s) (Ici s) s) (hb : ∀ s ≥ 0, d s ≤ c)
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ f 0 + c*t := by
  exact image_le_of_deriv_right_le_deriv_boundary (b := t)
    (hc.mono Icc_subset_Ici_self) (fun s hs => hd s hs.1)
    (B := fun u => f 0 + c*u) (B' := fun _ => c) (by simp) (by fun_prop)
    (fun s _ => by simpa using (((hasDerivAt_id' s).const_mul c).const_add (f 0)).hasDerivWithinAt)
    (fun s hs => hb s hs.1) ⟨ht, le_rfl⟩

/-- A decreasing matrix element cannot start negative if it bounds the derivative of a function bounded below. -/
theorem HeatData.strip (F : HeatData h T) (x y : E) (g d : ℝ → ℝ) (a : ℝ)
    (hp : ∀ s ≥ 0, 0 ≤ ⟪h (T s x), T s y⟫_ℝ)
    (hc : ContinuousOn g (Ici 0)) (hd : ∀ s ≥ 0, HasDerivWithinAt g (d s) (Ici s) s)
    (ha : ∀ s ≥ 0, a ≤ g s) (hb : ∀ s ≥ 0, d s ≤ 2 * ⟪T s x, T s y⟫_ℝ) :
    0 ≤ ⟪x,y⟫_ℝ := by
  have dec := slope (c := 0) ((F.cont x).inner (𝕜 := ℝ) (F.cont y)) (F.pair x y)
    (fun s hs => by linarith [hp s hs])
  have bound : ∀ s ≥ 0, d s ≤ 2 * ⟪x,y⟫_ℝ := by
    intro s hs
    have := dec s hs
    simp only [F.zero, Module.End.one_apply, zero_mul, add_zero] at this
    linarith [hb s hs]
  by_contra! hn
  let t := (g 0 - a + 1) / (-(2 * ⟪x,y⟫_ℝ))
  have ht : 0 ≤ t := div_nonneg (by linarith [ha 0 le_rfl]) (by linarith)
  have eq : t * (-(2 * ⟪x,y⟫_ℝ)) = g 0 - a + 1 := div_mul_cancel₀ _ (by linarith)
  linarith [ha t ht, slope hc hd bound t ht]

/-- Positivity on the range of the generator suffices for forms bounded below by a multiple of minus its square. -/
theorem HeatData.extend (F : HeatData h T) (hp : ∀ x, 0 ≤ ⟪x,h x⟫_ℝ)
    (L : Module.End ℝ E) (hl : ∀ x, h (L x) = L (h x)) (ht : ∀ t ≥ 0, ∀ x, T t (L x) = L (T t x))
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ x, -(C * ‖h x‖ ^ 2) ≤ ⟪x,L x⟫_ℝ)
    (hr : ∀ x, 0 ≤ ⟪h x,L (h x)⟫_ℝ) (x : E) : 0 ≤ ⟪x,L x⟫_ℝ := by
  have pos (u : E) : 0 ≤ ⟪h u,L u⟫_ℝ := by
    rw [F.sym]
    refine F.strip u (h (L u)) (fun t => -⟪T t u,T t (L u)⟫_ℝ)
      (fun t => -(-2 * ⟪h (T t u),T t (L u)⟫_ℝ)) (-(‖u‖ * ‖L u‖)) ?_
      (((F.cont u).inner (𝕜 := ℝ) (F.cont (L u))).neg) (fun s hs => (F.pair u (L u) s hs).neg) ?_ ?_
    · intro s hs
      rw [F.comm s hs, ht s hs, hl]
      exact hr _
    · intro s hs
      apply neg_le_neg
      exact (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul (F.contract s hs u) (F.contract s hs _) (norm_nonneg _) (norm_nonneg _))
    · intro s hs
      rw [F.comm s hs, F.sym]
      linarith
  refine F.strip x (L x) (fun t => C * ⟪T t x,T t (h x)⟫_ℝ)
    (fun t => C * (-2 * ⟪h (T t x),T t (h x)⟫_ℝ)) 0 ?_
    (continuousOn_const.mul ((F.cont x).inner (𝕜 := ℝ) (F.cont (h x))))
    (fun s hs => (F.pair x (h x) s hs).const_mul C) ?_ ?_
  · intro s hs
    rw [ht s hs]
    exact pos _
  · intro s hs
    rw [F.comm s hs]
    exact mul_nonneg hc (hp _)
  · intro s hs
    rw [F.comm s hs, real_inner_self_eq_norm_sq, ht s hs]
    linarith [hb (T s x)]

/-- The two directional form bounds imply the corresponding norm bound. -/
theorem HeatData.direction (F : HeatData h T) (p : Module.End ℝ E) (ps : p.IsSymmetric)
    (ph : ∀ x, h (p x) = p (h x)) (pt : ∀ t ≥ 0, ∀ x, T t (p x) = p (T t x))
    (plus : ∀ x, 0 ≤ ⟪x,h x + p x⟫_ℝ) (minus : ∀ x, 0 ≤ ⟪x,h x - p x⟫_ℝ)
    (x : E) : ‖p x‖ ^ 2 ≤ ‖h x‖ ^ 2 := by
  have id (u : E) : ⟪u,h (h u) - p (p u)⟫_ℝ = ‖h u‖ ^ 2 - ‖p u‖ ^ 2 := by
    rw [inner_sub_right, ← F.sym, ← ps, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [← sub_nonneg, ← id]
  refine F.strip x _ (fun t => ‖T t x‖ ^ 2 + ‖T t (p x)‖ ^ 2)
    (fun t => 2 * ⟪T t x,-h (T t x)⟫_ℝ + 2 * ⟪T t (p x),-h (T t (p x))⟫_ℝ)
    0 ?_ (((F.cont x).norm.pow 2).add ((F.cont (p x)).norm.pow 2))
    (fun s hs => (F.deriv x s hs).norm_sq.fun_add (F.deriv (p x) s hs).norm_sq)
    (fun _ _ => by positivity) ?_
  · intro s hs
    rw [map_sub, F.comm s hs, F.comm s hs, pt s hs, pt s hs]
    generalize T s x = u
    have a := plus (h u - p u)
    have b := minus (h u + p u)
    simp only [map_add, map_sub, ph, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right] at a b ⊢
    linarith [show ⟪p u,p (h u)⟫_ℝ = ⟪h u,p (p u)⟫_ℝ by rw [real_inner_comm, ps]]
  · intro s hs
    rw [map_sub, F.comm s hs, F.comm s hs, pt s hs, pt s hs, pt s hs, id, inner_neg_right, inner_neg_right]
    generalize T s x = u
    have a := plus (u - p u)
    have b := minus (u + p u)
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at a b
    linarith [show ⟪u,p (p u)⟫_ℝ = ‖p u‖ ^ 2 by rw [← ps, real_inner_self_eq_norm_sq],
      real_inner_self_eq_norm_sq (p u), sq_nonneg ‖p u‖, sq_nonneg ‖h u‖]

end
end TargetReconstruction.Cone.Algebra

namespace TargetReconstruction.Cone.Algebra
open scoped InnerProductSpace
noncomputable section

/-! ## Shifted momenta

For a parameter n, set qᵢ = pᵢ + e nᵢ h and A = C + (e + e²)|n|².
The gap is the quadratic form of A h² - ∑ qᵢ². At a fixed vector x the
parameter minimizing the gap is the normalized vector of mixed moments.
-/

abbrev Vec := Fin 3 → ℝ
def size (n : Vec) : ℝ := ∑ i, n i ^ 2
theorem size_nn (n : Vec) : 0 ≤ size n := Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (h : Module.End ℝ E) (p : Fin 3 → Module.End ℝ E)

def total (x : E) : ℝ := ∑ i, ‖p i x‖ ^ 2
def proj (n : Vec) : Module.End ℝ E := ∑ i, n i • p i
def mean (x : E) (i : Fin 3) := ⟪h x,p i x⟫_ℝ
def tilt (e : ℝ) (n : Vec) (i : Fin 3) := p i + (e * n i) • h
def coeff (C e : ℝ) (n : Vec) := C + (e + e^2) * size n
def gap (C e : ℝ) (n : Vec) (x : E) := coeff C e n * ‖h x‖^2 - total (tilt h p e n) x
def Bound (C e : ℝ) := ∀ n x, 0 ≤ gap h p C e n x

structure Family : Prop where
  hs : h.IsSymmetric
  ps : ∀ i, (p i).IsSymmetric
  hp : ∀ i x, h (p i x) = p i (h x)
  pp : ∀ i j x, p i (p j x) = p j (p i x)
  dir : ∀ n, size n = 1 → ∀ x, ‖proj p n x‖ ^ 2 ≤ ‖h x‖ ^ 2

variable {h p}

theorem Family.single (F : Family h p) (i : Fin 3) (x : E) : ‖p i x‖ ^ 2 ≤ ‖h x‖ ^ 2 := by
  have a := F.dir (fun j => if j = i then 1 else 0) (by simp [size]) x
  simpa [proj, ite_smul] using a

theorem Family.coarse (F : Family h p) (x : E) : total p x ≤ 3 * ‖h x‖ ^ 2 := by
  simpa [total] using (Finset.sum_le_sum (s := Finset.univ) fun i _ => F.single i x)

/-- The three mixed moments, divided by the energy squared, lie in the unit ball. -/
theorem Family.center (F : Family h p) (x : E) :
    ∃ m : Vec, size m ≤ 1 ∧ ∀ i, mean h p x i = m i * ‖h x‖^2 := by
  by_cases hx : ‖h x‖ = 0
  · refine ⟨0, by simp [size], fun i => ?_⟩
    simp [mean, norm_eq_zero.mp hx]
  let m : Vec := fun i => mean h p x i / ‖h x‖^2
  have hm (i) : mean h p x i = m i * ‖h x‖^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hx)).symm
  refine ⟨m, ?_, hm⟩
  by_contra! hbig
  let r := Real.sqrt (size m)
  have hr : 1 < r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _, show r ^ 2 = size m from Real.sq_sqrt (size_nn _)]
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = size m := Real.sq_sqrt (size_nn _)
  let n : Vec := fun i => m i / r
  have hn : size n = 1 := by
    simp only [size, n, div_pow, ← Finset.sum_div]
    exact div_eq_of_eq_mul (pow_ne_zero 2 hr0.ne') (by rw [one_mul, hr2]; rfl)
  have e : ⟪h x,proj p n x⟫_ℝ = r * ‖h x‖ ^ 2 := by
    simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, real_inner_smul_right]
    calc
      _ = ∑ i, m i ^ 2 / r * ‖h x‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
        change n i * mean h p x i = _
        rw [hm]; dsimp [n]; ring
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_div, show ∑ i, m i ^ 2 = r ^ 2 from hr2.symm,
          sq, mul_div_cancel_right₀ _ hr0.ne']
  have a := norm_sub_sq_real (h x) (proj p n x)
  rw [e] at a
  nlinarith [sq_nonneg ‖h x - proj p n x‖, F.dir n hn x,
    mul_pos (sub_pos.mpr hr) (sq_pos_of_ne_zero hx)]

theorem gap_expand (C e : ℝ) (n : Vec) (x : E) :
    gap h p C e n x = C * ‖h x‖ ^ 2 - total p x -
      e * ∑ i, (2 * n i * mean h p x i - n i ^ 2 * ‖h x‖ ^ 2) := by
  have eq (i) : ‖tilt h p e n i x‖^2 = ‖p i x‖^2 + (e + e^2) * n i ^ 2 * ‖h x‖^2 +
      e * (2 * n i * mean h p x i - n i ^ 2 * ‖h x‖ ^ 2) := by
    simp only [tilt, LinearMap.add_apply, LinearMap.smul_apply, norm_add_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mean]
    rw [real_inner_comm (h x)]
    ring
  simp only [gap, coeff, size, total, eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem centered (C e : ℝ) (he : 0 ≤ e) (x : E) (m : Vec)
    (hm : ∀ i, mean h p x i = m i * ‖h x‖^2) (n : Vec) :
    gap h p C e m x = C * ‖h x‖^2 - total p x - e * size m * ‖h x‖^2 ∧
    gap h p C e m x ≤ gap h p C e n x := by
  rw [gap_expand, gap_expand, size, mul_assoc e, Finset.sum_mul]
  constructor
  · congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [hm]; ring
  · apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ he
    exact Finset.sum_le_sum fun i _ => by
      rw [hm]
      linarith [sq_nonneg ((n i - m i) * ‖h x‖)]

theorem Family.initial (F : Family h p) (e : ℝ) (he : 0 ≤ e) : Bound h p (3+e) e := by
  intro n x
  obtain ⟨m, hm, hmx⟩ := F.center x
  obtain ⟨eq, le⟩ := centered (3+e) e he x m hmx n
  apply le_trans _ le
  rw [eq]
  linarith [F.coarse x, mul_le_mul_of_nonneg_right hm (mul_nonneg he (sq_nonneg ‖h x‖))]

variable {q : Fin 3 → Module.End ℝ E} {A : ℝ}

def diff (h : Module.End ℝ E) (q : Fin 3 → Module.End ℝ E) (A : ℝ) :=
  A • (h * h) - ∑ i, q i * q i

theorem diff_form (hs : h.IsSymmetric) (qs : ∀ i, (q i).IsSymmetric) (x : E) :
    ⟪x,diff h q A x⟫_ℝ = A * ‖h x‖^2 - total q x := by
  simp only [diff, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.sum_apply,
    inner_sub_right, real_inner_smul_right, inner_sum, total]
  rw [← hs x (h x), real_inner_self_eq_norm_sq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← qs i x (q i x), real_inner_self_eq_norm_sq]

theorem diff_comm (r : Module.End ℝ E) (rh : ∀ x, r (h x) = h (r x))
    (rq : ∀ i x, r (q i x) = q i (r x)) (x : E) : r (diff h q A x) = diff h q A (r x) := by
  simp only [diff, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.sum_apply,
    map_sub, map_smul, map_sum, rh, rq]

theorem Family.tilt_props (F : Family h p) (e : ℝ) (n : Vec) :
    let q := tilt h p e n
    (∀ i, (q i).IsSymmetric) ∧ (∀ i x, h (q i x) = q i (h x)) ∧
    (∀ i j x, q i (q j x) = q j (q i x)) := by
  refine ⟨fun i => (F.ps i).add (F.hs.smul (by simp)), ?_, ?_⟩
  · intros; simp [tilt, F.hp]
  · intro i j x
    simp only [tilt, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_add, F.hp]
    rw [F.pp i j, smul_comm (e * n i) (e * n j)]
    abel

/-- A single square accounts for the loss when testing the form on the three shifted momenta. -/
theorem Family.transfer (F : Family h p) (C e : ℝ) (n : Vec) (y : E) :
    ∑ i, gap h p C e n (tilt h p e n i y) ≤ coeff C e n * gap h p C e n (h y) := by
  obtain ⟨qs, hq, qq⟩ := F.tilt_props e n
  let q := tilt h p e n
  let A := coeff C e n
  let L := diff h q A
  have a (x) : gap h p C e n x = ⟪x,L x⟫_ℝ := (diff_form F.hs qs x).symm
  have b (i) : gap h p C e n (q i y) = ⟪q i (q i y),L y⟫_ℝ := by
    rw [a, qs i (q i y) (L y)]
    exact congrArg (fun u => ⟪q i y,u⟫_ℝ) (diff_comm (A := A) (q i) (fun x => (hq i x).symm) (qq i) y).symm
  have c : gap h p C e n (h y) = ⟪h (h y),L y⟫_ℝ := by
    rw [a, F.hs (h y) (L y)]
    exact congrArg (fun u => ⟪h y,u⟫_ℝ) (diff_comm (A := A) h (fun _ => rfl) hq y).symm
  change ∑ i, gap h p C e n (q i y) ≤ A * _
  simp only [b, c]
  rw [← sum_inner, ← real_inner_smul_left, ← sub_nonneg, ← inner_sub_left]
  change 0 ≤ ⟪A • h (h y) - ∑ i, q i (q i y), L y⟫_ℝ
  have el : A • h (h y) - ∑ i, q i (q i y) = L y := by simp [L, diff]
  rw [el]
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- The heat flow transfers any improved bound on the range of h back to the whole space. -/
theorem Family.extend {T : ℝ → Module.End ℝ E} (F : Family h p) (H : HeatData h T)
    (pos : ∀ x, 0 ≤ ⟪x,h x⟫_ℝ) (tp : ∀ t ≥ 0, ∀ i x, T t (p i x) = p i (T t x))
    (C e : ℝ) (he : 0 ≤ e) (hc : C ≤ 3 + e) (hr : ∀ n y, 0 ≤ gap h p C e n (h y)) :
    Bound h p C e := by
  intro n x
  obtain ⟨qs, hq, _⟩ := F.tilt_props e n
  let L := diff h (tilt h p e n) (coeff C e n)
  have a (z) : gap h p C e n z = ⟪z,L z⟫_ℝ := (diff_form F.hs qs z).symm
  rw [a]
  refine H.extend pos L (diff_comm h (fun _ => rfl) hq) ?_ (3+e-C) (by linarith)
    ?_ (fun y => by rw [← a]; exact hr n y) x
  · intro t ht
    apply diff_comm _ (H.comm t ht)
    intros; simp [tilt, H.comm t ht, tp t ht]
  · intro y
    rw [← a]
    have i := F.initial e he n y
    unfold gap coeff at i ⊢
    linarith

end
end TargetReconstruction.Cone.Algebra
