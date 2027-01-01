import IndexFour.Section

/-! # Local edge and length estimates for the interpolated pair -/

namespace IndexFour
noncomputable section
namespace Edge
open scoped Matrix Matrix.L2OpNorm

def mix (t : ℝ) (p q : Pair) : Pair := ((1 - t : ℝ) : ℂ) • p + (t : ℂ) • q

lemma height (k : Fin 3) :
    0 ≤ (k : ℝ) / 3 ∧ 0 ≤ 1 - (k : ℝ) / 3 ∧ (1 - (k : ℝ) / 3) * ((k : ℝ) / 3) ≤ 2/9 := by
  fin_cases k <;> norm_num

lemma mix_le {t : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ 1 - t) (p q : Pair) :
    len (mix t p q) ≤ (1 - t) * len p + t * len q := by
  unfold mix
  refine (len_add _ _).trans ?_
  rw [len_smul, len_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht, abs_of_nonneg ht']

/-- The squared length lost in interpolation is the weighted squared difference. -/
lemma mix_sq (t : ℝ) (p q : Pair) :
    sq (mix t p q) = (1-t) * sq p + t * sq q - (1-t) * t * len (q-p) ^ 2 := by
  rw [← len_sq, ← len_sq p, ← len_sq q, len_sub_comm]
  simp only [mix, len_flat, flat_add, flat_sub, flat_smul]
  rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp [Complex.mul_re]
  ring

lemma change_link {A V p q : Pair} {D C B : ℝ} (hd : len (A * p - q) ≤ D)
    (hc : ‖V - A‖ ≤ C) (hb : len p ≤ B) : len (V * p - q) ≤ D + C * B := by
  rw [show V * p - q = (A * p - q) + (V - A) * p by rw [sub_mul]; abel]
  exact (len_add _ _).trans (add_le_add hd ((len_mul _ _).trans
    (mul_le_mul hc hb (len_nonneg _) ((norm_nonneg _).trans hc))))

/-- Combine the errors on the two parallel sides of a square. -/
lemma transverse_mix {V p q p' q' : Pair} {D t θ B : ℝ}
    (ht : 0 ≤ t) (ht' : 0 ≤ 1-t) (hw : (1-t)*t ≤ 2/9) (hθ : 0 ≤ θ) (hb : 0 ≤ B)
    (lo : len (V * p' - p) ≤ D + t * θ * B) (hi : len (V * q' - q) ≤ D + (1-t) * θ * B) :
    len (V * mix t p' q' - mix t p q) ≤ D + 4/9 * θ * B := by
  have eq : V * mix t p' q' - mix t p q = mix t (V * p' - p) (V * q' - q) := by
    simp only [mix, mul_add, mul_smul_comm, smul_sub]
    abel
  rw [eq]
  refine (mix_le ht ht' _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left lo ht')
    (mul_le_mul_of_nonneg_left hi ht)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg hθ hb)]

variable {X : Type} [Fintype X] [DecidableEq X] {S : Sites X} {μ ν : Fin 4}
  {U : Links X} {V : Links (X × Fin 3)} {s : X → Pair} {θ : ℝ}

omit [Fintype X] [DecidableEq X] in
lemma stretch_zero (S : Sites X) (μ : Fin 4) (U : Links X) (s : X → Pair) (x : X) :
    stretch S μ U s (x, 0) = s x := by simp [stretch]

omit [Fintype X] [DecidableEq X] in
/-- All three longitudinal children have the same difference. -/
lemma longitudinal (h : Split S μ U V θ) (s : X → Pair) (x : X) (k : Fin 3) :
    len ((fund V (x,k) μ).1 * stretch S μ U s ((S.split μ).step μ (x,k)) - stretch S μ U s (x,k)) =
      len ((fund U x μ).1 * s (S.step μ x) - s x) / 3 := by
  have a : (fund V (x,0) μ).1 = 1 := congrArg XuGap.ActualFiniteSU2OverlapU01.fundamental (h.first x)
  have b : (fund V (x,1) μ).1 = 1 := congrArg XuGap.ActualFiniteSU2OverlapU01.fundamental (h.second x)
  have c : (fund V (x,2) μ).1 = (fund U x μ).1 := congrArg XuGap.ActualFiniteSU2OverlapU01.fundamental (h.third x)
  rw [split_same]
  have eq : (fund V (x,k) μ).1 * stretch S μ U s (forward S μ (x,k)) - stretch S μ U s (x,k) =
      (1/3 : ℂ) • ((fund U x μ).1 * s (S.step μ x) - s x) := by
    fin_cases k <;> simp [forward, a, b, c, stretch] <;> ext i j <;>
      norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] <;> ring
  rw [eq, len_smul]
  norm_num
  ring

/-- Three simultaneous bounds on a patch, keeping the edge directions separate. -/
structure Bounds (S : Sites X) (P : Patch S) (U : Links X) (s : X → Pair)
    (B L : ℝ) (d : Fin 4 → ℝ) : Prop where
  upper : ∀ x, P.vert x → len (s x) ≤ B
  lower : ∀ x, P.vert x → L ≤ sq (s x)
  edge : ∀ ν x, P.edge ν x → len ((fund U x ν).1 * s (S.step ν x) - s x) ≤ d ν

variable {P : Patch S} {B L C : ℝ} {d : Fin 4 → ℝ}

/-- At a positive height the patch contains both opposite edges of the square. -/
lemma transverse (h : Split S μ U V θ) (b : Bounds S P U s B L d) (hb : 0 ≤ B) (hθ : 0 ≤ θ)
    (ne : ν ≠ μ) (x : X) (k : Fin 3) (hx : P.edge ν x) (hk : k = 0 ∨ P.edge μ x) :
    len ((fund V (x,k) ν).1 * stretch S μ U s (S.step ν x,k) - stretch S μ U s (x,k)) ≤
      d ν + 4/9 * θ * B := by
  have lo := change_link (b.edge ν x hx) (h.low x ν ne k) (b.upper _ (P.right hx))
  rcases hk with rfl | hm
  · rw [stretch_zero, stretch_zero]
    refine lo.trans (add_le_add le_rfl ?_)
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, zero_mul]
    positivity
  obtain ⟨ht, ht', hw⟩ := height k
  apply transverse_mix ht ht' hw hθ hb lo
  refine change_link ?_ (h.high x ν ne k) ?_
  · rw [Matrix.mul_assoc (_ * _), ← Matrix.mul_assoc (star _),
      Matrix.mem_unitaryGroup_iff'.mp (fund U (S.step ν x) μ).2, one_mul, Matrix.mul_assoc,
      S.comm μ ν, ← mul_sub, len_link]
    exact b.edge ν _ (P.square ne.symm hm hx)
  · rw [len_link]
    exact b.upper _ (P.right (P.square ne hx hm))

/-- A split preserves the upper bound and costs at most two ninths of the squared edge bound. -/
lemma vertex (b : Bounds S P U s B L d) (hd : d μ ≤ C) (x : X) (k : Fin 3)
    (hx : P.vert x) (hk : k = 0 ∨ P.edge μ x) :
    len (stretch S μ U s (x,k)) ≤ B ∧ L - 2/9 * C^2 ≤ sq (stretch S μ U s (x,k)) := by
  rcases hk with rfl | hm
  · rw [stretch_zero]
    exact ⟨b.upper _ hx, sub_le_self _ (by positivity) |>.trans (b.lower _ hx)⟩
  obtain ⟨ht, ht', hw⟩ := height k
  let q := (fund U x μ).1 * s (S.step μ x)
  have hq : len q = len (s (S.step μ x)) := len_link _ _ _ _
  have hqs : sq q = sq (s (S.step μ x)) := by rw [← len_sq, hq, len_sq]
  change len (mix _ (s x) q) ≤ B ∧ _ ≤ sq (mix _ (s x) q)
  constructor
  · refine (mix_le ht ht' _ _).trans ?_
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_left (b.upper _ hx) ht',
      mul_le_mul_of_nonneg_left (b.upper _ (P.right hm)) ht]
  · rw [mix_sq, hqs]
    have loss := mul_le_mul hw (pow_le_pow_left₀ (len_nonneg _) ((b.edge μ x hm).trans hd) 2)
      (sq_nonneg _) (by norm_num)
    unfold q
    linarith only [loss, mul_le_mul_of_nonneg_left (b.lower _ hx) ht',
      mul_le_mul_of_nonneg_left (b.lower _ (P.right hm)) ht]

lemma advance {d' : Fin 4 → ℝ} (h : Split S μ U V θ) (b : Bounds S P U s B L d)
    (hb : 0 ≤ B) (hθ : 0 ≤ θ) (hd : d μ ≤ C)
    (same : d μ / 3 ≤ d' μ) (other : ∀ ν, ν ≠ μ → d ν + 4/9 * θ * B ≤ d' ν) :
    Bounds (S.split μ) (P.split μ) V (stretch S μ U s) B (L - 2/9 * C^2) d' := by
  constructor
  · exact fun ⟨x,k⟩ hx => (vertex b hd x k hx.1 hx.2).1
  · exact fun ⟨x,k⟩ hx => (vertex b hd x k hx.1 hx.2).2
  · rintro ν ⟨x,k⟩ hx
    by_cases ne : ν = μ
    · subst ν
      simp only [Patch.split, if_pos rfl] at hx
      rw [longitudinal h]
      exact (div_le_div_of_nonneg_right (b.edge μ x hx) (by norm_num)).trans same
    · simp only [Patch.split, if_neg ne] at hx
      rw [split_other S ne]
      exact (transverse h b hb hθ ne x k hx.1 hx.2).trans (other ν ne)

/-- A split costs at most this much on each transverse edge. -/
def gain (B : ℝ) (j : ℕ) : ℝ := 4/9 * ((1/4)^j / 95) * B

def cap (B D : ℝ) (j : ℕ) : ℝ := (1/3)^j * (D + 16/95 * B)

/-- Subtracting the tail of the geometric sum leaves room for all gains in this round. -/
def start (B D : ℝ) (j : ℕ) : ℝ := cap B D j - 36 * gain B j

lemma start_next (B D : ℝ) (j : ℕ) :
    start B D (j+1) = start B D j / 3 + 3 * gain B j := by
  unfold start cap gain
  rw [pow_succ, pow_succ]
  ring

/-- After k splits exactly the first k directions have been divided by three. -/
def schedule (B D : ℝ) (j k : ℕ) (ν : Fin 4) : ℝ :=
  if ν.val < k then start B D j / 3 + (k - 1 : ℝ) * gain B j
  else start B D j + k * gain B j

lemma schedule_step (hb : 0 ≤ B) (D : ℝ) (j k : ℕ) (hk : k < 4) (hm : μ.val = k) :
    schedule B D j k μ ≤ cap B D j ∧
    schedule B D j k μ / 3 ≤ schedule B D j (k+1) μ ∧
    ∀ ν, ν ≠ μ → schedule B D j k ν + gain B j ≤ schedule B D j (k+1) ν := by
  have hg : 0 ≤ gain B j := by unfold gain; positivity
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp only [schedule, hm, lt_self_iff_false, if_false, start]
    linarith only [mul_le_mul_of_nonneg_right hk' hg, hg]
  · simp only [schedule, hm, lt_self_iff_false, if_false, Nat.lt_succ_self, if_true, Nat.cast_succ]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hg]
  · intro ν ne
    have hne : ν.val ≠ k := fun h => ne (Fin.ext (h.trans hm.symm))
    by_cases lt : ν.val < k
    · simp only [schedule, if_pos lt, if_pos (show ν.val < k+1 by omega), Nat.cast_succ]
      exact le_of_eq (by ring)
    · simp only [schedule, if_neg lt, if_neg (show ¬ ν.val < k+1 by omega), Nat.cast_succ]
      exact le_of_eq (by ring)

def minimumSq (B D L : ℝ) (j : ℕ) : ℝ :=
  L - (D + 16/95 * B)^2 + (cap B D j)^2

lemma minimum_next (B D L : ℝ) (j : ℕ) :
    minimumSq B D L (j+1) = minimumSq B D L j - 4 * (2/9 * (cap B D j)^2) := by
  unfold minimumSq cap
  rw [pow_succ]
  ring

variable {link : ∀ m, Links (Level X m)} {D : ℝ}

def AtLevel (S : Sites X) (P : Patch S) (link : ∀ m, Links (Level X m)) (s : X → Pair)
    (m : ℕ) (B L : ℝ) (d : Fin 4 → ℝ) : Prop :=
  Bounds (S.level m) (P.level m) (link m) (pull S link s m) B L d

/-- Propagate the estimates up to any split within one round. -/
lemma inside (hs : Splits S link) (hb : 0 ≤ B) (j : ℕ)
    (a : AtLevel S P link s (4*j) B L (fun _ => start B D j)) (k : ℕ) (hk : k ≤ 4) :
    AtLevel S P link s (4*j+k) B (L - k * (2/9 * (cap B D j)^2)) (schedule B D j k) := by
  induction k with
  | zero =>
    have h : schedule B D j 0 = fun _ => start B D j := by funext ν; simp [schedule]
    simpa only [h, Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero] using a
  | succ k ih =>
    have hk' : k < 4 := by omega
    have hm : (dir (4*j+k)).val = k := by simp only [dir]; omega
    obtain ⟨hc, hsame, hother⟩ := schedule_step hb D j k hk' hm
    have split := hs (4*j+k)
    rw [show (4*j+k)/4 = j by omega] at split
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact advance split (ih (by omega)) hb (by positivity) hc hsame hother

/-- At round boundaries the directional bounds agree, and the total squared loss telescopes. -/
lemma rounds (hs : Splits S link) (hb : 0 ≤ B)
    (up : ∀ x, P.vert x → len (s x) ≤ B) (lo : ∀ x, P.vert x → L ≤ sq (s x))
    (hd : Near S P (link 0) s D) (j : ℕ) :
    AtLevel S P link s (4*j) B (minimumSq B D L j) (fun _ => start B D j) := by
  induction j with
  | zero =>
    rw [show minimumSq B D L 0 = L by simp [minimumSq, cap],
      show start B D 0 = D by unfold start cap gain; rw [pow_zero, pow_zero]; ring]
    exact Bounds.mk up lo hd
  | succ j ih =>
    have done : schedule B D j 4 = fun _ => start B D (j+1) := by
      funext ν
      rw [schedule, if_pos ν.isLt, start_next]
      norm_num
    have b := inside hs hb j ih 4 le_rfl
    rw [done, Nat.cast_ofNat, ← minimum_next] at b
    rw [Nat.mul_succ]
    exact b

end Edge

open Edge

/-- Edge decay on an arbitrary patch, with the geometric tail rounded up. -/
theorem edgeDecay : EdgeDecay := by
  intro X _ _ S link hs P s B D hb _ up hd j
  have b := rounds hs hb up (fun x _ => sq_nonneg' (s x)) hd j
  unfold AtLevel at b
  intro ν x hx
  refine (b.edge ν x hx).trans ?_
  have hg : 0 ≤ gain B j := by unfold gain; positivity
  exact (sub_le_self (cap B D j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 36) hg)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hb] : D + 16/95 * B ≤ D + B/5) (by positivity))

/-- Unit data with initial differences at most one fortieth keep squared length at least 19/20. -/
theorem lengthKept : LengthKept := by
  intro X _ _ S link hs P s hu hd j y hy
  have lo : ∀ x, P.vert x → 1 ≤ sq (s x) := by
    intro x hx
    rw [← len_sq, hu x hx, one_pow]
  have b := rounds hs (by norm_num : (0:ℝ) ≤ 1) (fun x hx => (hu x hx).le) lo hd j
  unfold AtLevel at b
  refine le_trans ?_ (b.lower y hy)
  unfold minimumSq
  exact le_add_of_le_of_nonneg (by norm_num) (sq_nonneg _)

end
end IndexFour

example : IndexFour.EdgeDecay := IndexFour.edgeDecay
example : IndexFour.LengthKept := IndexFour.lengthKept
#print axioms IndexFour.edgeDecay
#print axioms IndexFour.lengthKept
