import Recon.Proof.VacTools
/-! The node `ChargeVacuum`: Cauchy-Schwarz for the charge of radius `2m` against the sum of `~ m³` translates of the word. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac
namespace CV
variable {T : Theory}

/-- `B` is `A` moved by `y`. -/
def Moved (y : E4) (A B : Module.End ℂ T.U.smooth) : Prop :=
  ∀ v : T.U.smooth, T.U.trans y (A v) = (B ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)

theorem Moved.mul {y : E4} {A B A' B' : Module.End ℂ T.U.smooth} (h : Moved y A B) (h' : Moved y A' B') : Moved y (A * A') (B * B') := fun v => by
  rw [Module.End.mul_apply, Module.End.mul_apply, h]
  congr 2
  exact Subtype.ext (h' v)

theorem Moved.add {y : E4} {A B A' B' : Module.End ℂ T.U.smooth} (h : Moved y A B) (h' : Moved y A' B') : Moved y (A + A') (B + B') := fun v => by
  simp only [LinearMap.add_apply, Submodule.coe_add, map_add]
  rw [h, h']

theorem moved_wop (hf : Fields T) (y : E4) (l : Word T.L) : Moved y (wop T l) (wop T (move y l)) := by
  induction l with
  | nil => intro v; simp [wop, move]
  | cons p l ih =>
    have e : wop T (move y (p :: l)) = T.field p.1 (Deriv.tr y p.2) * wop T (move y l) := by simp [wop, move]
    rw [wop_cons, e]
    exact Moved.mul (fun v => move_field hf p.1 y p.2 v) ih

theorem Moved.ev (hf : Fields T) {y : E4} {A B : Module.End ℂ T.U.smooth} (h : Moved y A B) : ev T B = ev T A := by
  have e := h T.Ω
  have o : (⟨T.U.trans y T.Ω, PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω := Subtype.ext (hf.vacuum_trans y)
  rw [o] at e
  simp only [Recon.Vac.ev]
  rw [← e]
  conv_lhs => rw [← hf.vacuum_trans y]
  exact LinearIsometryEquiv.inner_map_map _ _ _

/-- The anticommutator with the moved word is that of the charge moved back. -/
theorem back (hf : Fields T) (J : T.L) (f : Test) (y : E4) (l : Word T.L) :
    ev T (T.field J f * wop T (move y l) + wop T (move y l) * T.field J f) =
      ev T (T.field J (Deriv.tr (-y) f) * wop T l + wop T l * T.field J (Deriv.tr (-y) f)) := by
  have a : Moved y (T.field J (Deriv.tr (-y) f)) (T.field J f) := fun v => by
    have e : Deriv.tr y (Deriv.tr (-y) f) = f := by ext x; simp
    have := move_field hf J y (Deriv.tr (-y) f) v
    rwa [e] at this
  exact Moved.ev hf ((a.mul (moved_wop hf y l)).add ((moved_wop hf y l).mul a))

/-- Numbers with `m |c|² ≤ K` for all large `m` are zero. -/
theorem zero_of_bound {c : ℂ} {K : ℝ} {m₀ : ℕ} (h : ∀ m : ℕ, m₀ ≤ m → m * ‖c‖ ^ 2 ≤ K) : c = 0 := by
  by_contra k
  have p : 0 < ‖c‖ ^ 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (K / ‖c‖ ^ 2)
  have a := h (max m₀ m) (le_max_left _ _)
  rw [div_lt_iff₀ p] at hm
  have : (m : ℝ) ≤ (max m₀ m : ℕ) := by exact_mod_cast le_max_right _ _
  nlinarith

/-- The arithmetic of the last step. -/
theorem arith {a d p q N x C C' m : ℝ} (x0 : 0 ≤ x) (N0 : 0 < N) (C0 : 0 < C') (m1 : 1 ≤ m)
    (h : N * x ≤ a * p + q * d) (h1 : d ^ 2 + a ^ 2 ≤ C * (2 * m + 1) ^ 2) (h2 : p ^ 2 + q ^ 2 ≤ C' * N) (h3 : m ^ 3 ≤ C' * N) : m * x ^ 2 ≤ 9 * |C| * C' ^ 2 := by
  have s1 : (N * x) ^ 2 ≤ (d ^ 2 + a ^ 2) * (p ^ 2 + q ^ 2) :=
    (pow_le_pow_left₀ (by positivity) h 2).trans (by nlinarith [sq_nonneg (a * q - p * d)])
  have s2 : C * (2 * m + 1) ^ 2 ≤ |C| * (9 * m ^ 2) := by
    refine mul_le_mul (le_abs_self C) (by nlinarith) (by positivity) (abs_nonneg _)
  have s3 : (N * x) ^ 2 ≤ |C| * (9 * m ^ 2) * (C' * N) := s1.trans (mul_le_mul (h1.trans s2) h2 (by positivity) (by positivity))
  have s4 : N * x ^ 2 ≤ |C| * (9 * m ^ 2) * C' := le_of_mul_le_mul_left (by linarith [s3]) N0
  have s5 : m ^ 3 * x ^ 2 ≤ C' * (|C| * (9 * m ^ 2) * C') :=
    (mul_le_mul_of_nonneg_right h3 (sq_nonneg x)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left s4 C0.le)
  refine le_of_mul_le_mul_left (a := m ^ 2) ?_ (by positivity)
  linarith [s5]

end CV

open CV in
/-- **`ChargeVacuum`**, from `ChargeNorm`, `WordNorm`, `ProfileShift`. -/
theorem chargeVacuum (hN : ChargeNorm) (hW : WordNorm) (hS : ProfileShift) : ChargeVacuum := by
  intro T hf loc sp J Jb h l cl pl c R hc
  obtain ⟨C, b, f, hF⟩ := hN T hf loc J Jb h
  obtain ⟨C', A, adj, hY⟩ := hW T hf loc sp l cl pl
  have C0 : 0 < C' := by
    obtain ⟨Y, h1, h2, -⟩ := hY 1
    have p : (0 : ℝ) < Y.card := by exact_mod_cast h2.card_pos
    by_contra k
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 k) p.le
    norm_num at h1; linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (max R 0 + b)
  refine zero_of_bound (K := 9 * |C| * C' ^ 2) (m₀ := max M 1) fun m hm => ?_
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right M 1).trans hm
  have mM : max R 0 + b ≤ (m : ℝ) := hM.trans (by exact_mod_cast (le_max_left M 1).trans hm)
  have R1 := le_max_left R 0
  have R2 := le_max_right R 0
  have n2 : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  obtain ⟨prof, nq⟩ := hF (2 * m)
  obtain ⟨Y, h3, hne, near, nw⟩ := hY m
  have pr := prof (2 * m - b) (by linarith) (by rw [n2]; linarith)
  have re : ∀ x, conj (f (2 * m) x) = f (2 * m) x := by
    obtain ⟨-, η, χ, e, -⟩ := pr
    intro x; rw [e, Complex.conj_ofReal]
  have each : ∀ y ∈ Y, c = -⟪(T.field Jb (f (2 * m)) T.Ω : T.H), (wop T (move y l) T.Ω : T.H)⟫_ℂ + ⟪(A y T.Ω : T.H), (T.field J (f (2 * m)) T.Ω : T.H)⟫_ℂ := by
    intro y hy
    obtain ⟨y0, ys⟩ := near y hy
    have s := hS 1 (2 * m - b) m (-y) _ (by simp [y0]) (by positivity) (by linarith) (by simpa [spaceSq] using ys) pr
    rw [← hc _ _ (by linarith) s, ← back hf]
    simp only [ev, LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, inner_add_right]
    rw [adjK hf h.star re, adj y (T.field J (f (2 * m)) T.Ω) T.Ω]
  have tot : (Y.card : ℂ) * c = -⟪(T.field Jb (f (2 * m)) T.Ω : T.H), ∑ y ∈ Y, (wop T (move y l) T.Ω : T.H)⟫_ℂ +
      ⟪∑ y ∈ Y, (A y T.Ω : T.H), (T.field J (f (2 * m)) T.Ω : T.H)⟫_ℂ := by
    rw [inner_sum, sum_inner, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul]
  have cs : (Y.card : ℝ) * ‖c‖ ≤ ‖(T.field Jb (f (2 * m)) T.Ω : T.H)‖ * ‖∑ y ∈ Y, (wop T (move y l) T.Ω : T.H)‖ +
      ‖∑ y ∈ Y, (A y T.Ω : T.H)‖ * ‖(T.field J (f (2 * m)) T.Ω : T.H)‖ := by
    have := congrArg norm tot
    rw [norm_mul, Complex.norm_natCast] at this
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))
    rw [norm_neg]; exact norm_inner_le_norm _ _
  rw [n2] at nq
  exact arith (norm_nonneg _) (by exact_mod_cast hne.card_pos) C0 m1 cs nq nw h3

example : ChargeNorm → WordNorm → ProfileShift → ChargeVacuum := chargeVacuum

end Recon.Vac
