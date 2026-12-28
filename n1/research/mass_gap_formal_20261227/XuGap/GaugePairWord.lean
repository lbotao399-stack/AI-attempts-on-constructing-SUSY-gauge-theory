import XuGap.CenteredRows

/-!
# Gauge invariance of the actual plus spin-pair contractions

The two spin indices of one pair share a colour at the same site.
Sum that colour separately for each pair, in the original word order.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {n : ℕ} {L P : Type*}

def plusLabel (x : BoxSite n) (a : Fin 3) : MajoranaPairs n := ((x,0),a)

def plusSlot (x : BoxSite n) (a : Fin 3) (s : Fin 2) : FullSlot n := ((0,s),x,a)

theorem colour_column (u : GaugeSU) (a b : Fin 3) :
    ∑ c, adjColor u c a * adjColor u c b = if a = b then 1 else 0 := by
  have h := congrArg (fun A => A a b) (unitary.star_mul_self_of_mem (adjColor_unitary u))
  have hr (i j : Fin 3) : star (adjColor u i j) = adjColor u i j := adjColor_real u i j
  simpa only [mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply, hr,
    Matrix.one_apply] using h

theorem gauge_plusSlot (g : BoxSite n → GaugeSU) (x : BoxSite n) (c : Fin 3)
    (a : Fin 2) (s : ChiralPair) (y : BoxSite n) (b : Fin 3) :
    fullGauge g (plusSlot x c a) (s,y,b) =
      (if (0,a) = s then if x = y then adjColor (g x) c b else 0 else 0) := by
  rw [fullGauge, identity_kronecker_edge]
  simp only [plusSlot, colorGauge, edgeMatrix, of_apply, id_eq]

theorem gauge_line_sum (g : BoxSite n → GaugeSU) (x : BoxSite n) (i j : FullSlot n) :
    (∑ c, fullGauge g (plusSlot x c 0) i * fullGauge g (plusSlot x c 1) j) =
      ∑ c, (1 : CBlock (FullSlot n)) (plusSlot x c 0) i *
        (1 : CBlock (FullSlot n)) (plusSlot x c 1) j := by
  rcases i with ⟨s,y,a⟩
  rcases j with ⟨t,z,b⟩
  simp only [gauge_plusSlot]
  simp only [Matrix.one_apply, plusSlot, Prod.mk.injEq]
  by_cases hs : ((0,0) : ChiralPair) = s
  · by_cases ht : ((0,1) : ChiralPair) = t
    · by_cases hy : x = y
      · by_cases hz : x = z
        · subst s t y z
          simp [colour_column, ite_mul, eq_comm]
        · simp [hz]
      · simp [hy]
    · simp [ht]
  · simp only [hs, if_false, false_and, zero_mul]

def pairedRows (x : L → BoxSite n) (c : L → Fin 3) :=
  lineRows (fun i => plusLabel (x i) (c i))

variable [NeZero n] [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
theorem pairedRows_mul (x : L → BoxSite n) (c : L → Fin 3)
    (Y : CBlock (FullSlot n)) (k : Paired L) (i : FullSlot n) :
    (pairedRows x c * Y) k i = Y (plusSlot (x k.1) (c k.1) k.2) i := by
  simp only [pairedRows, lineRows, coordinateRows, mul_apply, submatrix_apply, id_eq,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

theorem colour_word_expand (x : L → BoxSite n) (Y : CBlock (FullSlot n))
    (u : Paired L → FullSlot n) :
    (∑ c : L → Fin 3, linearWord (pairedRows x c * Y) u) =
      ∏ a, ∑ b, Y (plusSlot (x a) b 0) (u (a,0)) * Y (plusSlot (x a) b 1) (u (a,1)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [linearWord, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, pairedRows_mul]

theorem colour_word_gauge (x : L → BoxSite n) (g : BoxSite n → GaugeSU)
    (u : Paired L → FullSlot n) :
    (∑ c : L → Fin 3, linearWord (pairedRows x c * fullGauge g) u) =
      ∑ c : L → Fin 3, linearWord (pairedRows x c) u := by
  have h := colour_word_expand x 1 u
  simp only [Matrix.mul_one] at h
  rw [colour_word_expand, h]
  simp only [gauge_line_sum]

end XuGap

#print axioms XuGap.colour_column
#print axioms XuGap.gauge_plusSlot
#print axioms XuGap.gauge_line_sum
#print axioms XuGap.pairedRows_mul
#print axioms XuGap.colour_word_expand
#print axioms XuGap.colour_word_gauge
