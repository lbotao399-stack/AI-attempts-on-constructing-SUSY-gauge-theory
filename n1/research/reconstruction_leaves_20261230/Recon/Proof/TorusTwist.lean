import Recon.Stmt.Torus

/-!
# The seam matrices of the cover (nodes 1 and 2)

`twist y` depends on two bits, one for each of the first two axes. It is multiplicative in the bits up to a central sign, so conjugation and the
adjoint matrix are multiplicative (`tw_conj`, `sg_add`). A shift of the cover adds to the bits what the shift of the representative in the period does
(`bit_shift`).
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi GoT LatticeMove MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1AdjointAlgebraU01

/-! ## Two bits -/

/-- The transition matrix from its bits. -/
def tw (p q : Bool) : SU2 := (if q then Magnetic.omega1 else 1) * (if p then Magnetic.omega0 else 1)

/-- The sign of a color component from the bits. -/
def sg (p q : Bool) (a : Fin 3) : ℝ := (if q then (![-1, 1, -1] : Fin 3 → ℝ) a else 1) * (if p then (![1, -1, -1] : Fin 3 → ℝ) a else 1)

theorem sg_sq (p q : Bool) (a : Fin 3) : sg p q a * sg p q a = 1 := by
  cases p <;> cases q <;> fin_cases a <;> norm_num [sg]

theorem sg_add (p q p' q' : Bool) (a : Fin 3) : sg (xor p p') (xor q q') a = sg p q a * sg p' q' a := by
  cases p <;> cases q <;> cases p' <;> cases q' <;> fin_cases a <;> norm_num [sg]

theorem adj_zero : adMatrix Magnetic.omega0 = Matrix.diagonal ![1, -1, -1] := by
  ext i j
  change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 0 * colorBasis j * star (colorBasis 0)) : ℝ) : ℂ) = _
  fin_cases i <;> fin_cases j <;>
    simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num

theorem adj_one : adMatrix Magnetic.omega1 = Matrix.diagonal ![-1, 1, -1] := by
  ext i j
  change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 1 * colorBasis j * star (colorBasis 1)) : ℝ) : ℂ) = _
  fin_cases i <;> fin_cases j <;>
    simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num

/-- The adjoint matrix of a transition matrix. -/
theorem adj_tw (p q : Bool) : adMatrix (tw p q) = Matrix.diagonal fun a => (sg p q a : ℂ) := by
  rw [tw, adjoint_mul]
  have h1 : adMatrix (if q then Magnetic.omega1 else 1) = Matrix.diagonal fun a => ((if q then (![-1, 1, -1] : Fin 3 → ℝ) a else 1 : ℝ) : ℂ) := by
    cases q
    · simpa using adjoint_one
    · simp only [if_true, adj_one]; refine congrArg Matrix.diagonal (funext fun a => ?_); fin_cases a <;> simp
  have h0 : adMatrix (if p then Magnetic.omega0 else 1) = Matrix.diagonal fun a => ((if p then (![1, -1, -1] : Fin 3 → ℝ) a else 1 : ℝ) : ℂ) := by
    cases p
    · simpa using adjoint_one
    · simp only [if_true, adj_zero]; refine congrArg Matrix.diagonal (funext fun a => ?_); fin_cases a <;> simp
  rw [h1, h0, Matrix.diagonal_mul_diagonal]
  funext a; simp only [sg, Complex.ofReal_mul]

/-- The central element `-1`. -/
def neg : SU2 := Magnetic.omega0 * Magnetic.omega0

theorem mat_inj {u v : SU2} (h : fundamental u = fundamental v) : u = v := XuGap.ActualSU2HaarU01.mat_injective h

theorem fund_neg : fundamental neg = -1 := by
  change colorBasis 0 * colorBasis 0 = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two]

open XuGap.ActualU1GaugeAdmissionU01 (fund_mul)

theorem neg_comm (g : SU2) : neg * g = g * neg := mat_inj (by rw [fund_mul, fund_mul, fund_neg, neg_one_mul, mul_neg_one])

theorem neg_neg : neg * neg = 1 := mat_inj (by
  rw [fund_mul, fund_neg, neg_one_mul, _root_.neg_neg]; rfl)

theorem one_sq : Magnetic.omega1 * Magnetic.omega1 = neg := mat_inj (by
  rw [fund_neg]
  change colorBasis 1 * colorBasis 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two])

theorem omega_swap : Magnetic.omega0 * Magnetic.omega1 = neg * (Magnetic.omega1 * Magnetic.omega0) := mat_inj (by
  rw [fund_mul neg, fund_neg, neg_one_mul, fund_mul, fund_mul]
  exact Magnetic.omega_flux)

/-- Transition matrices multiply up to a central element. -/
theorem tw_mul (p q p' q' : Bool) : ∃ c : SU2, (∀ g, c * g = g * c) ∧ tw p q * tw p' q' = c * tw (xor p p') (xor q q') := by
  have s (g : SU2) : Magnetic.omega0 * (Magnetic.omega1 * g) = neg * (Magnetic.omega1 * (Magnetic.omega0 * g)) := by
    rw [← mul_assoc, omega_swap]; simp only [mul_assoc]
  have t (g : SU2) : Magnetic.omega1 * (Magnetic.omega1 * g) = neg * g := by rw [← mul_assoc, one_sq]
  have u (g : SU2) : Magnetic.omega0 * (Magnetic.omega0 * g) = neg * g := by rw [← mul_assoc]; rfl
  have u' : Magnetic.omega0 * Magnetic.omega0 = neg := rfl
  have w (g : SU2) : Magnetic.omega1 * (neg * g) = neg * (Magnetic.omega1 * g) := by rw [← mul_assoc, ← neg_comm, mul_assoc]
  have w' : Magnetic.omega1 * neg = neg * Magnetic.omega1 := (neg_comm _).symm
  have n1 (g : SU2) : neg * (neg * g) = g := by rw [← mul_assoc, neg_neg, one_mul]
  have key : tw p q * tw p' q' = tw (xor p p') (xor q q') ∨ tw p q * tw p' q' = neg * tw (xor p p') (xor q q') := by
    cases p <;> cases q <;> cases p' <;> cases q' <;>
      simp [tw, mul_assoc, s, t, u, u', w, w', n1, one_sq, omega_swap, neg_neg]
  rcases key with h | h
  · exact ⟨1, fun g => by rw [one_mul, mul_one], by rw [h, one_mul]⟩
  · exact ⟨neg, neg_comm, h⟩

/-- Conjugations by transition matrices compose. -/
theorem tw_conj (p q p' q' : Bool) (g : SU2) :
    tw p q * (tw p' q' * g * (tw p' q')⁻¹) * (tw p q)⁻¹ = tw (xor p p') (xor q q') * g * (tw (xor p p') (xor q q'))⁻¹ := by
  obtain ⟨c, hc, h⟩ := tw_mul p q p' q'
  have : tw p q * (tw p' q' * g * (tw p' q')⁻¹) * (tw p q)⁻¹ = (tw p q * tw p' q') * g * (tw p q * tw p' q')⁻¹ := by group
  rw [this, h]
  calc _ = c * (tw (xor p p') (xor q q') * g * (tw (xor p p') (xor q q'))⁻¹) * c⁻¹ := by group
    _ = _ := by rw [hc, mul_inv_cancel_right]

/-! ## The bits of a site -/

variable {n : ℕ} [NeZero n]

/-- The copy of the period on one axis. -/
def bit (i : Fin (2 * n)) : Bool := decide (n ≤ i.val)

omit [NeZero n] in
theorem twist_tw (y : Site (2 * n)) : Magnetic.twist y = tw (bit y.1) (bit y.2.1) := by simp [Magnetic.twist, tw, bit]

theorem bit_embed (i : Fin n) : bit (Magnetic.reduce (2 * n) i) = false := by
  simp [bit, Periodic.embed_val]

theorem half_add {n i c : ℕ} (hi : i < 2 * n) (hc : c < 2 * n) :
    n ≤ (i + c) % (2 * n) ↔ ¬ (n ≤ i ↔ n ≤ (i % n + c) % (2 * n)) := by
  have big {k : ℕ} (h : ¬ k < 2 * n) (h' : k < 4 * n) : k % (2 * n) = k - 2 * n := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h : n ≤ i
  · have m : i % n = i - n := by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [m]
    by_cases h1 : i + c < 2 * n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [big h1 (by omega)]
      by_cases h2 : i - n + c < 2 * n
      · rw [Nat.mod_eq_of_lt h2]; omega
      · rw [big h2 (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (not_le.1 h)]; tauto

/-- One axis: the bit after a step is the bit before it plus the bit of the moved representative. -/
theorem bit_add (i c : Fin (2 * n)) : bit (i + c) = xor (bit i) (bit (Magnetic.reduce (2 * n) (Magnetic.reduce n i) + c)) := by
  have e : (Magnetic.reduce (2 * n) (Magnetic.reduce n i)).val = i.val % n := Periodic.embed_val _
  have h := half_add i.2 c.2
  simp only [bit, Fin.val_add, e, h]
  by_cases a : n ≤ i.val <;> by_cases b : n ≤ (i.val % n + c.val) % (2 * n) <;> simp [a, b]

theorem reduce_add (i c : Fin (2 * n)) : Magnetic.reduce n (i + c) = Magnetic.reduce n i + Magnetic.reduce n c := by
  apply Fin.ext
  change (i + c).val % n = (Magnetic.reduce n i + Magnetic.reduce n c).val
  rw [Fin.val_add, Fin.val_add, Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl)]
  exact Nat.add_mod _ _ _

theorem reduce_cls (d : ℤ) : Magnetic.reduce n (cls (2 * n) d) = cls n d := by
  apply Fin.ext
  have hn : (0 : ℤ) < n := Int.natCast_pos.2 (NeZero.pos n)
  have h0 : 0 ≤ d % ((2 * n : ℕ) : ℤ) := Int.emod_nonneg _ (by push_cast; omega)
  have h1 : 0 ≤ d % (n : ℤ) := Int.emod_nonneg _ hn.ne'
  change (d % ((2 * n : ℕ) : ℤ)).toNat % n = (d % (n : ℤ)).toNat
  apply Int.ofNat_inj.1
  rw [Int.natCast_mod, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
  exact Int.emod_emod_of_dvd d (by push_cast; exact Dvd.intro_left 2 rfl)

/-- Translations of the cover lie over translations of the period. -/
theorem fold_shift (d : Fin 4 → ℤ) (y : Site (2 * n)) : Magnetic.fold (shiftSite d y) = shiftSite d (Magnetic.fold y) := by
  simp only [Magnetic.fold, shiftSite, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, reduce_add, reduce_cls]

/-- The shift of the representative in the period, conjugated by the copy, is the shift itself. -/
theorem twist_conj_shift (d : Fin 4 → ℤ) (y : Site (2 * n)) (g : SU2) :
    Magnetic.twist y * (Magnetic.twist (shiftSite d (Magnetic.embed (Magnetic.fold y))) * g *
      (Magnetic.twist (shiftSite d (Magnetic.embed (Magnetic.fold y))))⁻¹) * (Magnetic.twist y)⁻¹ =
    Magnetic.twist (shiftSite d y) * g * (Magnetic.twist (shiftSite d y))⁻¹ := by
  simp only [twist_tw, tw_conj]
  simp only [shiftSite, Magnetic.fold, Magnetic.embed, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
  rw [← bit_add, ← bit_add]

/-- The sign of a color component at a site of the cover. -/
def ysgn (y : Site (2 * n)) (a : Fin 3) : ℝ := sg (bit y.1) (bit y.2.1) a

omit [NeZero n] in
theorem adj_twist (y : Site (2 * n)) : adMatrix (Magnetic.twist y) = Matrix.diagonal fun a => (ysgn y a : ℂ) := by rw [twist_tw, adj_tw]; rfl

omit [NeZero n] in
theorem adjColor_twist (y : Site (2 * n)) (a b : Fin 3) : adjColor (Magnetic.twist y) a b = if a = b then ysgn y a else 0 := by
  have h := congrFun (congrFun (adj_twist y) a) b
  rw [Matrix.diagonal_apply] at h
  change ((adjColor (Magnetic.twist y) a b : ℝ) : ℂ) = _ at h
  split
  · rw [if_pos ‹_›] at h; exact_mod_cast h
  · rw [if_neg ‹_›] at h; exact_mod_cast h

omit [NeZero n] in
theorem ysgn_sq (y : Site (2 * n)) (a : Fin 3) : ysgn y a * ysgn y a = 1 := sg_sq _ _ _

/-- The signs add along a shift. -/
theorem ysgn_shift (d : Fin 4 → ℤ) (y : Site (2 * n)) (a : Fin 3) :
    ysgn (shiftSite d y) a = ysgn y a * ysgn (shiftSite d (Magnetic.embed (Magnetic.fold y))) a := by
  unfold ysgn
  rw [← sg_add]
  simp only [shiftSite, Magnetic.fold, Magnetic.embed, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
  rw [← bit_add, ← bit_add]

/-- The link of the cover at a shifted site, from the representative in the period. -/
theorem lift_shift (d : Fin 4 → ℤ) (U : Config n) (y : Site (2 * n)) (μ : Fin 4) :
    Magnetic.lift U (shiftSite d y, μ) =
      Magnetic.twist y * Magnetic.lift U (shiftSite d (Magnetic.embed (Magnetic.fold y)), μ) * (Magnetic.twist y)⁻¹ := by
  simp only [Magnetic.lift, fold_shift, Periodic.fold_embed]
  exact (twist_conj_shift d y _).symm

/-- The sign of the gluino in the variables of this file. -/
theorem csgn_eq (d : Fin 4 → ℤ) (i : Slot n) : csgn d i = (ysgn (shiftSite d (Magnetic.embed i.1)) i.2.2 : ℂ) := by
  rw [csgn, adjColor_twist, if_pos rfl]

theorem csgn_sq (d : Fin 4 → ℤ) (i : Slot n) : csgn d i * csgn d i = 1 := by
  rw [csgn_eq]; exact_mod_cast ysgn_sq _ _

theorem csgn_star (d : Fin 4 → ℤ) (i : Slot n) : star (csgn d i) = csgn d i := by
  rw [csgn_eq]; exact Complex.conj_ofReal _

theorem csgn_ne (d : Fin 4 → ℤ) (i : Slot n) : csgn d i ≠ 0 := fun h => by simpa [h] using csgn_sq d i

/-- One step is a shift. -/
theorem advance_eq {m : ℕ} [NeZero m] (y : Site m) (μ : Fin 4) : advance y μ = shiftSite (Pi.single μ 1) y := by
  have h0 : cls m 0 = 0 := Fin.ext (by simp [cls])
  have h1 : cls m 1 = 1 := Fin.ext (by
    change ((1 : ℤ) % m).toNat = _
    rw [Fin.val_one', ← Int.toNat_natCast (1 % m)]; push_cast; rfl)
  refine site_ext fun ν => ?_
  rw [coord_shift, coord_advance]
  by_cases h : ν = μ
  · subst h; rw [if_pos rfl, Pi.single_eq_same, h1]
  · rw [if_neg h, Pi.single_eq_of_ne h, h0, add_zero]

/-! ## The nodes -/

/-- **Node 1.** -/
theorem twistDiag : TwistDiag := fun n _ y a b =>
  ⟨fun h => by rw [adjColor_twist, if_neg h], by rw [adjColor_twist, if_pos rfl, sq, ysgn_sq]⟩

/-- **Node 2.** -/
theorem liftMove : LiftMove := fun n _ d U l => by
  simp only [Magnetic.lift, cmove, fold_shift, Periodic.fold_embed]
  exact twist_conj_shift d l.1 _

example : TwistDiag := twistDiag
example : LiftMove := liftMove

end Recon.Torus
#print axioms Recon.Torus.twistDiag
#print axioms Recon.Torus.liftMove
