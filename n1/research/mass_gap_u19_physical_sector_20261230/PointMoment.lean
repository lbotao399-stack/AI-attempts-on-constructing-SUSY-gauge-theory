import PhysicalSector.Kernel
import PhysicalSector.Vector
import PhysicalSector.Concentration
import PhysicalSector.Scaling

/-! Point values average at strict time separation. Reflection of the
word gives a variance bound with only mixed functions on the right. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes Recon
open scoped InnerProductSpace ComplexConjugate Topology
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {k : ℕ} {T : Theory} {F : (Fin k → Fin 4 → ℂ) → ℂ}

theorem reflected_times {x : Fin k → E4} (hx : x ∈ later k) :
    ∀ i j, i < j → reflected Zero.refl x i 0 < reflected Zero.refl x j 0 := by
  intro i j ij
  induction i using Fin.addCases with
  | left i =>
    rw [(reflected_at _ _ _).1]
    induction j using Fin.addCases with
    | left j =>
      rw [(reflected_at _ _ _).1]
      simpa [Zero.refl_apply] using hx.1 j.rev i.rev (Fin.rev_lt_rev.mpr (by simpa using ij))
    | right j =>
      rw [(reflected_at _ _ _).2, Zero.refl_apply, if_pos rfl]
      exact lt_trans (neg_neg_of_pos (hx.2 i.rev)) (hx.2 j)
  | right i =>
    rw [(reflected_at _ _ _).2]
    induction j using Fin.addCases with
    | left j =>
      change k + i.val < j.val at ij
      omega
    | right j =>
      rw [(reflected_at _ _ _).2]
      exact hx.1 i j (by simpa using ij)

theorem shifted_point (op : Operators T) {V : Fin k → T.L} (c : Continues T V F)
    {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tube k) (t : ℝ) : F (upAll t z) = F z := by
  have core := Core.of_fields op.fields op.relativity.spectrum
  obtain ⟨κ, hκ⟩ := heatExists
  obtain ⟨A, hA, _⟩ := allPointVectors T core κ hκ
  obtain ⟨W, hW, _, shift⟩ := boundary T core κ hκ A hA k V
  have e := continues_unique c hW
  exact (e (shift_tube hz ((t : ℂ) * Complex.I))).trans ((shift z hz t).trans (e hz).symm)

theorem point_second (op : Operators T) {V : Fin k → T.L} {x : Fin k → E4} (hx : x ∈ later k)
    (c : Continues T V F) {B : (Fin (k+k) → Fin 4 → ℂ) → ℂ}
    (b : Continues T (reflected T.star V) B) :
    ‖F (euclid x)‖^2 ≤ (B (euclid (reflected Zero.refl x))).re := by
  have core := Core.of_fields op.fields op.relativity.spectrum
  obtain ⟨κ, hκ⟩ := heatExists
  obtain ⟨A, hA, _⟩ := allPointVectors T core κ hκ
  choose W hW eq _shift using boundary T core κ hκ A hA
  have p := pointPairing T core κ hκ A hA W hW k k V V _
    (euclid_memP hx) _ (euclid_memP hx)
  rw [continues_unique b (hW _ _) (euclid_mem' (reflected_times hx)),
    continues_unique c (hW _ _) (euclid_mem' hx.1), eq _ _ _ (euclid_memP hx)]
  unfold reflected
  rw [euclid_reflected, ← p]
  have e := norm_inner_le_norm (𝕜 := ℂ) (T.Ω : T.H) (A k V (euclid x) : T.H)
  rw [op.fields.vacuum_norm, one_mul] at e
  exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

variable {M : Mixture} {o : Ops} {S : Schwinger} {P : Points}
    {D : Decomposition M.T}
    {G : D.Λ → ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ}

theorem sharp_average (b : Built S P o M) (op : Operators M.T) (hd : Decomposes D)
    (hc : ∀ᵐ a ∂D.μ, ∀ k (V : Fin k → Label), Continues (D.F a).theory (fun j => M.read (V j)) (G a k V))
    (V : Fin (k+1) → Label) {x : Fin (k+1) → E4} (hx : ∀ i j, i < j → x i 0 < x j 0) :
    Integrable (fun a => G a _ V (euclid x)) D.μ ∧
      (∫ a, G a _ V (euclid x) ∂D.μ) = P _ x V := by
  rw [← b.value _ V x hx]
  exact point_average op hd _ (b.continues _ V) (hc.mono fun _ h => h _ V) (euclid_mem' hx)

set_option maxHeartbeats 800000 in
theorem sharp_variance (b : Built S P o M) (op : Operators M.T) (hd : Decomposes D)
    (hc : ∀ᵐ a ∂D.μ, ∀ k (V : Fin k → Label), Continues (D.F a).theory (fun j => M.read (V j)) (G a k V))
    (V : Fin 2 → Label) {x : Fin 2 → E4} (hx : ∀ i j, i < j → x i 0 < x j 0)
    {y : Fin 2 → E4} (hy : y ∈ later 2) {t : ℝ} (eq : euclid y = upAll t (euclid x))
    (z c : ℂ) :
    Integrable (fun a => ‖z * G a 2 V (euclid x) - c‖^2) D.μ ∧
    (∫ a, ‖z * G a 2 V (euclid x) - c‖^2 ∂D.μ) ≤
      ‖z‖^2 * (P 4 (reflected Zero.refl y) (reflected o.star V)).re + ‖c‖^2 -
      2 * (z * P 2 x V * conj c).re := by
  obtain ⟨i, e⟩ := sharp_average b op hd hc V hx
  obtain ⟨j, d⟩ := sharp_average (k := 3) b op hd hc (reflected (k := 2) o.star V) (x := reflected Zero.refl y) (reflected_times (k := 2) hy)
  have r (a : D.Λ) : (fun l => M.read (reflected o.star V l)) =
      reflected (D.F a).theory.star (fun l => M.read (V l)) := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [(reflected_at _ _ _).1, (reflected_at _ _ _).1, ← b.star]
    · rw [(reflected_at _ _ _).2, (reflected_at _ _ _).2]
  have bound : ∀ᵐ a ∂D.μ, ‖z * G a 2 V (euclid x)‖^2 ≤
      (((‖z‖^2 : ℝ) : ℂ) * G a 4 (reflected o.star V) (euclid (reflected Zero.refl y))).re := by
    filter_upwards [hd.operators, hc] with a h g
    have h4 := g _ (reflected o.star V)
    rw [r a] at h4
    have u := point_second h hy (g 2 V) h4
    rw [eq, shifted_point h (g 2 V) (euclid_mem' hx)] at u
    rw [norm_mul, mul_pow, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left u (sq_nonneg _)
  have l := variance (i.const_mul z) (j.const_mul ((‖z‖^2 : ℝ) : ℂ)) bound c
  rw [integral_const_mul, integral_const_mul, e, d, Complex.re_ofReal_mul] at l
  exact l

#print axioms PhysicalSector.reflected_times
#print axioms PhysicalSector.shifted_point
#print axioms PhysicalSector.point_second
#print axioms PhysicalSector.sharp_average
#print axioms PhysicalSector.sharp_variance
end PhysicalSector
