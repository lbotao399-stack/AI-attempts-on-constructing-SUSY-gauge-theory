import IndexFour.Statements
import WilsonCompare.Intertwine

noncomputable section
namespace IndexFour
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1BlockShiftU01
open IndexTransport
namespace Sums

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The inclusion of a set of coordinates. -/
def incl (f : I → J) : Matrix J I ℂ := Matrix.of fun i j => if i = f j then 1 else 0

omit [Fintype I] [DecidableEq I] in
lemma mul_incl (f : I → J) (B : Matrix J J ℂ) (i : J) (j : I) :
    (B * incl f) i j = B i (f j) := by
  simp [Matrix.mul_apply, incl]

omit [DecidableEq I] [Fintype J] in
lemma incl_mul {f : I → J} (hf : Function.Injective f) (A : Matrix I I ℂ) (i j : I) :
    (incl f * A) (f i) j = A i j := by
  classical
  simp [Matrix.mul_apply, incl, hf.eq_iff]

omit [DecidableEq I] in
lemma inclusion {f : I → J} (hf : Function.Injective f) (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (hin : ∀ i j, B (f i) (f j) = A i j)
    (hout : ∀ i j, (∀ l, i ≠ f l) → B i (f j) = 0) :
    B * incl f = incl f * A := by
  ext i j
  rw [mul_incl]
  by_cases h : ∃ l, i = f l
  · obtain ⟨l, rfl⟩ := h
    rw [incl_mul hf, hin]
  · push_neg at h
    rw [hout i j h]
    simp [Matrix.mul_apply, incl, h]

def term (A : Matrix I I ℂ) (k : ℕ) := (signCoeff k : ℂ) • (rest A)^k

lemma term_mul {A : Matrix I I ℂ} {B : Matrix J J ℂ} {U : Matrix J I ℂ}
    (e : B * U = U * A) (k : ℕ) : term B k * U = U * term A k := by
  rw [term, term, Matrix.smul_mul, Matrix.mul_smul,
    WilsonCompare.intertwine_power (WilsonCompare.intertwine_rest e)]

omit [Fintype I] [DecidableEq I] in
lemma entrywise (F : ℕ → Matrix I I ℂ) : Summable F ↔ ∀ i j, Summable (fun k => F k i j) := by
  change Summable (fun k i j => F k i j) ↔ _
  simp only [Pi.summable]

variable [Nonempty I] {A : Matrix I I ℂ} {B : Matrix J J ℂ} {f : I → J}

/-- Convergence on a summand gives convergence in every column belonging to it. -/
lemma column (a : Covered A) (e : B * incl f = incl f * A) (i : J) (j : I) :
    Summable (fun k => term B k i (f j)) := by
  have s := (entrywise (term A)).mp (WilsonCompare.summable_sign a)
  simp_rw [← mul_incl f _ i j, term_mul e, Matrix.mul_apply]
  exact summable_sum fun l _ => (s l j).mul_left _

/-- A diagonal entry of the sign agrees with its value on the corresponding summand. -/
lemma diagonal (hf : Function.Injective f) (a : Covered A) (e : B * incl f = incl f * A)
    (s : Summable (term B)) (i : I) : matrixSign B (f i) (f i) = matrixSign A i i := by
  have z := WilsonCompare.intertwine_sum (U := incl f) (term B) (term A) s
    (WilsonCompare.summable_sign a) (term_mul e)
  have m : matrixSign B * incl f = incl f * matrixSign A := by
    change ((1/16:ℂ) • B * ∑' k, term B k) * _ = _ * ((1/16:ℂ) • A * ∑' k, term A k)
    rw [Matrix.mul_assoc, z, ← Matrix.mul_assoc, Matrix.smul_mul, e, ← Matrix.mul_smul, Matrix.mul_assoc]
  rw [← mul_incl f (matrixSign B) (f i) i, m, incl_mul hf]

omit [Nonempty I] in
/-- A map respecting shifts and spin intertwines the Wilson kernels. -/
lemma kernel_mul (W : WilsonFrame I) (V : WilsonFrame J) (U : Matrix J I ℂ)
    (t : ∀ i, V.T i * U = U * W.T i) (g : ∀ i, V.gamma i * U = U * W.gamma i)
    (c : V.chir * U = U * W.chir) : V.H * U = U * W.H := by
  have ts (i) : star (V.T i) * U = U * star (W.T i) := by
    calc
      _ = star (V.T i) * U * (W.T i * star (W.T i)) := by rw [W.shiftR, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc _ U, ← t, ← Matrix.mul_assoc,
        V.shiftL, Matrix.one_mul]
  have inc (i) : V.inc i * U = U * W.inc i := by
    have lap : V.lap i * U = U * W.lap i := by
      simp only [WilsonFrame.lap, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, t, ts]
    have diff : V.diff i * U = U * W.diff i := by
      simp only [WilsonFrame.diff, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, t, ts]
    rw [WilsonFrame.inc, WilsonFrame.inc, Matrix.add_mul, Matrix.mul_add, lap,
      Matrix.mul_assoc, diff, ← Matrix.mul_assoc, g, Matrix.mul_assoc]
  have h0 : V.H0 * U = U * W.H0 := by
    simp only [WilsonFrame.H0, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.one_mul, Matrix.mul_one, Matrix.sum_mul, Matrix.mul_sum, inc]
  rw [WilsonFrame.H, WilsonFrame.H, Matrix.mul_assoc, h0, ← Matrix.mul_assoc, c, Matrix.mul_assoc]

variable {X C D : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D]

def placeMap (X : Type) (u : C → D) (p : Place X C) : Place X D := (p.1, p.2.1, u p.2.2)

omit [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
lemma inj {u : C → D} (hu : Function.Injective u) : Function.Injective (placeMap X u) := by
  rintro ⟨x, a, i⟩ ⟨y, b, j⟩
  simp [placeMap, hu.eq_iff]

/-- Lift a colour summand through the shifts and the spin action. -/
lemma lift (S : Sites X) (h : Colour X C) (k : Colour X D) {u : C → D} (hu : Function.Injective u)
    (hin : ∀ x μ i j, (k x μ).1 (u i) (u j) = (h x μ).1 i j)
    (hout : ∀ x μ i j, (∀ l, i ≠ u l) → (k x μ).1 i (u j) = 0) :
    (frame S k).H * incl (placeMap X u) = incl (placeMap X u) * (frame S h).H := by
  have spin (M : Matrix (Fin 4) (Fin 4) ℂ) :
      onSpin M * incl (placeMap X u) = incl (placeMap X u) * onSpin M := by
    apply inclusion (inj hu)
    · intro i j
      simp [placeMap, onSpin, blockShift, Matrix.one_apply, hu.eq_iff]
    · intro i j hi
      have ne : i.2.2 ≠ u j.2.2 := fun e => hi (i.1, i.2.1, j.2.2) (by simp [placeMap, ← e])
      simp [placeMap, onSpin, blockShift, Matrix.one_apply, ne]
  refine kernel_mul _ _ _ (fun μ => ?_) (fun _ => spin _) (spin _)
  change hop S k μ * _ = _ * hop S h μ
  apply inclusion (inj hu)
  · intro i j
    simp [hop_apply, placeMap, hin]
  · intro i j hi
    have ne : ∀ l, i.2.2 ≠ u l := fun l e => hi (i.1, i.2.1, l) (by simp [placeMap, ← e])
    simp [hop_apply, placeMap, hout _ _ _ _ ne]

end Sums
open Sums

/-- The two summands exhaust the columns of the sign series for a direct sum. -/
theorem sumIndex : SumIndex := by
  intro X C D _ _ _ _ _ _ _ _ _ S h k a b
  have l := lift S h (plus h k) (u := Sum.inl) Sum.inl_injective (by intros; rfl) (by
    rintro x μ (i | i) j hi
    · exact (hi i rfl).elim
    · rfl)
  have r := lift S k (plus h k) (u := Sum.inr) Sum.inr_injective (by intros; rfl) (by
    rintro x μ (i | i) j hi
    · rfl
    · exact (hi i rfl).elim)
  let B := (frame S (plus h k)).H
  have s : Summable (term B) := by
    apply (entrywise _).mpr
    rintro i ⟨x, σ, j | j⟩
    · exact column (covered a) l i (x, σ, j)
    · exact column (covered b) r i (x, σ, j)
  have dl (x : X) (σ : Fin 4) (j : C) :
      matrixSign B (x, σ, Sum.inl j) (x, σ, Sum.inl j) =
        matrixSign (frame S h).H (x, σ, j) (x, σ, j) :=
    diagonal (inj Sum.inl_injective) (covered a) l s (x, σ, j)
  have dr (x : X) (σ : Fin 4) (j : D) :
      matrixSign B (x, σ, Sum.inr j) (x, σ, Sum.inr j) =
        matrixSign (frame S k).H (x, σ, j) (x, σ, j) :=
    diagonal (inj Sum.inr_injective) (covered b) r s (x, σ, j)
  have tr : (matrixSign B).trace = (matrixSign (frame S h).H).trace + (matrixSign (frame S k).H).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Place, Fintype.sum_prod_type, Fintype.sum_sum_type,
      dl, dr, Finset.sum_add_distrib]
  unfold signIndex
  rw [tr]
  ring

/-- Sum the common diagonal over the copy type, which may be empty. -/
theorem copyIndex : CopyIndex := by
  intro X C K _ _ _ _ _ _ _ _ S h a
  have hu (p : K) : Function.Injective (fun i : C => (i, p)) := fun _ _ e => congrArg Prod.fst e
  have e (p : K) := lift S h (copies h K) (hu p) (by simp [copies]) (by
    rintro x μ ⟨i, q⟩ j hi
    have ne : q ≠ p := fun eq => hi i (by simp [eq])
    simp [copies, Matrix.one_apply, ne])
  let B := (frame S (copies h K)).H
  have s : Summable (term B) := by
    apply (entrywise _).mpr
    rintro i ⟨x, σ, j, p⟩
    exact column (covered a) (e p) i (x, σ, j)
  have d (x : X) (σ : Fin 4) (j : C) (p : K) :
      matrixSign B (x, σ, j, p) (x, σ, j, p) = matrixSign (frame S h).H (x, σ, j) (x, σ, j) :=
    diagonal (inj (hu p)) (covered a) (e p) s (x, σ, j)
  have tr : (matrixSign B).trace = (Fintype.card K : ℂ) * (matrixSign (frame S h).H).trace := by
    simp [Matrix.trace, Place, Fintype.sum_prod_type, d, Finset.mul_sum, nsmul_eq_mul]
  unfold signIndex
  rw [tr]
  ring

namespace Sums

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Conjugation by an involution kills the trace of an odd factor times an even one. -/
lemma odd_trace {E A P : Matrix I I ℂ} (sq : E * E = 1) (odd : E * A = -(A * E))
    (even : Commute E P) : (A * P).trace = 0 := by
  have h : (A * P).trace = -(A * P).trace := by
    calc
      _ = (E * (A * P) * E).trace := by rw [Matrix.trace_mul_cycle, sq, one_mul]
      _ = _ := by
        rw [← mul_assoc E A, odd, neg_mul, neg_mul, mul_assoc A E, even.eq,
          ← mul_assoc A P, mul_assoc, sq, mul_one, Matrix.trace_neg]
  exact (mul_eq_zero.mp (show (2 : ℂ) * (A * P).trace = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h)).resolve_left (by norm_num)

variable [Nonempty I] (W : WilsonFrame I)

/-- Zero commutator error identifies the square with the spin-independent Gram expression. -/
lemma square_comm (t : ∀ i j, Commute (W.T i) (W.T j)) (E : Matrix I I ℂ)
    (a : ∀ i, Commute E (W.T i)) (b : ∀ i, Commute E (star (W.T i))) :
    Commute E (W.H ^ 2) := by
  have err := W.H_square_error (e := 0) (fun i j _ => Switch.fromCommute (t i j))
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero, sub_eq_iff_eq_add] at err
  have c (i j) : Commute E (W.crossGram i j) := by
    rw [WilsonFrame.crossGram, star_sub, star_one]
    exact (((Commute.one_right E).sub_right (b i)).mul_right
      ((Commute.one_right E).sub_right (((a j).add_right (b j)).smul_right _))).mul_right
        ((Commute.one_right E).sub_right (a i))
  rw [err, WilsonFrame.gramSum]
  exact ((((((c 0 1).add_right (c 0 2)).add_right (c 0 3)).add_right (c 1 2)).add_right
    (c 1 3)).add_right (c 2 3)).add_right (Commute.one_right E)

/-- The chirality and one gamma matrix suffice to cancel all contributions to the trace. -/
lemma trace_kernel (P : Matrix I I ℂ) (hc : Commute W.chir P) (hg : Commute (W.gamma 0) P) :
    (W.H * P).trace = 0 := by
  have mass (Q : Matrix I I ℂ) (hq : Commute (W.gamma 0) Q) : (W.chir * Q).trace = 0 :=
    odd_trace (W.gammaSq 0) (by rw [W.graded, neg_neg]) hq
  have inc (i) : (W.chir * W.inc i * P).trace = 0 := by
    have odd : W.chir * (W.chir * W.gamma i) = -(W.chir * W.gamma i * W.chir) := by
      rw [W.graded i, mul_neg, ← mul_assoc, W.graded i]
    rw [WilsonFrame.inc, mul_add, add_mul, Matrix.trace_add, mul_assoc W.chir (W.lap i),
      mass _ ((W.spin_lap 0 i).mul_right hg), zero_add, ← mul_assoc W.chir (W.gamma i),
      mul_assoc _ (W.diff i), odd_trace W.chirSq odd ((W.chir_diff i).mul_right hc)]
  simp only [WilsonFrame.H, WilsonFrame.H0, mul_add, mul_neg, mul_one, Finset.mul_sum,
    add_mul, neg_mul, Finset.sum_mul, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sum,
    inc, mass P hg, Finset.sum_const_zero, neg_zero, add_zero]

/-- Commuting shifts force the index to vanish, even for an empty carrier. -/
lemma commuting {J : Type} [Fintype J] [DecidableEq J] (V : WilsonFrame J)
    (t : ∀ i j, Commute (V.T i) (V.T j)) : signIndex V.H = 0 := by
  cases isEmpty_or_nonempty J with
  | inl h => simp [signIndex, Matrix.trace]
  | inr h =>
    let P := ∑' k, term V.H k
    have c (E : Matrix J J ℂ) (a : ∀ i, Commute E (V.T i)) (b : ∀ i, Commute E (star (V.T i))) :
        Commute E P := by
      apply Commute.tsum_right
      intro k
      exact (((Commute.one_right E).sub_right ((square_comm V t E a b).smul_right
        (1/256:ℂ))).pow_right k).smul_right (signCoeff k : ℂ)
    have tr := trace_kernel V P (c _ V.signs V.chir_star) (c _ (V.spins 0) (V.spin_star 0))
    change -(((1/16:ℂ) • V.H) * P).trace / 2 = 0
    rw [Matrix.smul_mul, Matrix.trace_smul, tr, smul_zero, neg_zero, zero_div]

end Sums

/-- For trivial colour all shifts commute by the site axiom. -/
theorem trivialColour : TrivialColour := by
  intro X C _ _ _ _ S
  apply commuting
  intro i j
  have q : (S.step i).trans (S.step j) = (S.step j).trans (S.step i) := Equiv.ext fun x => S.comm j i x
  change hop S (trivial X C) i * hop S (trivial X C) j = hop S (trivial X C) j * hop S (trivial X C) i
  simp only [hop, blockShift_mul, q]
  rfl

end IndexFour
end

example : IndexFour.SumIndex := IndexFour.sumIndex
example : IndexFour.CopyIndex := IndexFour.copyIndex
example : IndexFour.TrivialColour := IndexFour.trivialColour

#print axioms IndexFour.sumIndex
#print axioms IndexFour.copyIndex
#print axioms IndexFour.trivialColour
