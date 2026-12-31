import ChargeSquare.Spectrum

/-! Each good letter spends at least twice its absolute undotted weight. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel Recon.Free

def base : ℂˣ := Units.mk0 2 (by norm_num)
def spinPoint : SL2 × SL2 := (Sl2.dg base, 1)
def scalar (j : ℤ) : ℂ := ((base ^ j : ℂˣ) : ℂ)
def band (n : ℕ) : Set ℂ := {a | ∃ j : ℤ, 2 * |j| ≤ (n : ℤ) ∧ a = scalar j}

theorem scalar_eq (j : ℤ) : scalar j = ((2 : ℝ) ^ j : ℝ) := by
  simp [scalar, base, Complex.ofReal_zpow]

theorem injective_scalar : Function.Injective scalar := by
  intro i j h
  rw [scalar_eq, scalar_eq, Complex.ofReal_inj] at h
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective h

theorem scalar_add (i j : ℤ) : scalar (i+j) = scalar i * scalar j := by
  simp only [scalar, zpow_add, Units.val_mul]

theorem single_bound {l : FreeModel.Name} (h : l.Good) : 2 * |nlw l| ≤ (l.wt : ℤ) := by
  obtain ⟨t,c,a,b⟩ := l
  simp only [nlw, Name.Good, Name.wt, Fin.sum_univ_two, Nat.cast_add, Nat.cast_ofNat] at h ⊢
  rw [abs_eq_max_neg, mul_max_of_nonneg _ _ (by norm_num : (0 : ℤ) ≤ 2), max_le_iff]
  fin_cases t <;> simp at h <;> omega

theorem word_bound (L : List FreeModel.Name) (h : ∀ l ∈ L, l.Good) :
    2 * |lws L| ≤ (wt L : ℤ) := by
  induction L with
  | nil => simp [lws,wt]
  | cons l L ih =>
    rw [show lws (l :: L) = nlw l + lws L by simp [lws],
      show wt (l :: L) = l.wt + wt L by simp [wt], Nat.cast_add]
    have h₁ := single_bound (h l (by simp))
    have h₂ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    linarith [abs_add_le (nlw l) (lws L)]

theorem free_support {n : ℕ} {v : Alg} (h : v ∈ Low n) :
    Roots (rotA spinPoint).toLinearMap (band n) v := by
  refine roots_span ?_ h.1
  rintro _ ⟨L,⟨_,hl,hn⟩,rfl⟩
  exact ⟨scalar (lws L),⟨_,(word_bound L hl).trans (by exact_mod_cast hn),rfl⟩,lw_word L base⟩

end ChargeSquare

#print axioms ChargeSquare.scalar_eq
#print axioms ChargeSquare.injective_scalar
#print axioms ChargeSquare.scalar_add
#print axioms ChargeSquare.single_bound
#print axioms ChargeSquare.word_bound
#print axioms ChargeSquare.free_support
