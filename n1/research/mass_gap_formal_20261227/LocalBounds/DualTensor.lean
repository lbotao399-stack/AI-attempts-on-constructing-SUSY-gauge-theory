import LocalBounds.Cartesian

/-!
A component form of the dual current for each orientation.
The coefficient sign is separated from the Levi-Civita tensor.
-/

noncomputable section
namespace XuGap.DualTensor
open Hook (I eps e)
open D1
open Cartesian

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4000
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem switch12 (i j r s : I) : eps i j r s = -eps j i r s := by
  have h : ![e i,e j,e r,e s] = ![e j,e i,e r,e s] ∘ Equiv.swap (0:I) 1 := by
    funext k; fin_cases k <;> rfl
  unfold Hook.eps
  rw [h]
  exact (Matrix.detRowAlternating (n := I) (R := ℝ)).map_swap _ (show (0:I) ≠ 1 by decide)

private theorem zero12 (i r s : I) : eps i i r s = 0 := by
  linarith only [switch12 i i r s]

private theorem switch13 (i j r s : I) : eps i j r s = -eps r j i s := by
  have h : ![e i,e j,e r,e s] = ![e r,e j,e i,e s] ∘ Equiv.swap (0:I) 2 := by
    funext k; fin_cases k <;> rfl
  unfold Hook.eps
  rw [h]
  exact (Matrix.detRowAlternating (n := I) (R := ℝ)).map_swap _ (show (0:I) ≠ 2 by decide)

private theorem zero13 (i j s : I) : eps i j i s = 0 := by
  linarith only [switch13 i j i s]

private theorem switch14 (i j r s : I) : eps i j r s = -eps s j r i := by
  have h : ![e i,e j,e r,e s] = ![e s,e j,e r,e i] ∘ Equiv.swap (0:I) 3 := by
    funext k; fin_cases k <;> rfl
  unfold Hook.eps
  rw [h]
  exact (Matrix.detRowAlternating (n := I) (R := ℝ)).map_swap _ (show (0:I) ≠ 3 by decide)

private theorem zero14 (i j r : I) : eps i j r i = 0 := by
  linarith only [switch14 i j r i]

private theorem switch23 (i j r s : I) : eps i j r s = -eps i r j s := by
  have h : ![e i,e j,e r,e s] = ![e i,e r,e j,e s] ∘ Equiv.swap (1:I) 2 := by
    funext k; fin_cases k <;> rfl
  unfold Hook.eps
  rw [h]
  exact (Matrix.detRowAlternating (n := I) (R := ℝ)).map_swap _ (show (1:I) ≠ 2 by decide)

private theorem zero23 (i j s : I) : eps i j j s = 0 := by
  linarith only [switch23 i j j s]

private theorem switch24 (i j r s : I) : eps i j r s = -eps i s r j := by
  have h : ![e i,e j,e r,e s] = ![e i,e s,e r,e j] ∘ Equiv.swap (1:I) 3 := by
    funext k; fin_cases k <;> rfl
  unfold Hook.eps
  rw [h]
  exact (Matrix.detRowAlternating (n := I) (R := ℝ)).map_swap _ (show (1:I) ≠ 3 by decide)

private theorem zero24 (i j r : I) : eps i j r j = 0 := by
  linarith only [switch24 i j r j]

private theorem switch34 (i j r s : I) : eps i j r s = -eps i j s r := by
  have h : ![e i,e j,e r,e s] = ![e i,e j,e s,e r] ∘ Equiv.swap (2:I) 3 := by
    funext k; fin_cases k <;> rfl
  unfold Hook.eps
  rw [h]
  exact (Matrix.detRowAlternating (n := I) (R := ℝ)).map_swap _ (show (2:I) ≠ 3 by decide)

private theorem zero34 (i j r : I) : eps i j r r = 0 := by
  linarith only [switch34 i j r r]

def volume (B : I → I → V) (i j : I) : V :=
  ∑ r, ∑ s, (eps i j r s : ℂ) • B r s

private theorem volSwap (B : I → I → V) (i j : I) :
    volume B i j = -volume B j i := by
  unfold volume
  simp only [switch12 i j, Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]

private theorem volSelf (B : I → I → V) (i : I) : volume B i i = 0 := by
  simp [volume,zero12]

private theorem vol01 (B : I → I → V) :
    volume B 0 1 = B 2 3 - B 3 2 := by
  have h : eps 0 1 2 3 = 1 := by exact Hook.orientation
  have h' : eps 0 1 3 2 = -1 := by rw [switch34, h]
  simp only [volume,Fin.sum_univ_four, zero12, zero13, zero14, zero23, zero24, zero34, h, h',
    Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,zero_smul,one_smul,
    neg_smul,zero_add,add_zero, sub_eq_add_neg]

private theorem vol02 (B : I → I → V) :
    volume B 0 2 = B 3 1 - B 1 3 := by
  have h : eps 0 2 3 1 = 1 := by rw [switch24 0 2 3 1, switch34 0 1 3 2, Hook.orientation, neg_neg]
  have h' : eps 0 2 1 3 = -1 := by rw [switch34, h]
  simp only [volume,Fin.sum_univ_four, zero12, zero13, zero14, zero23, zero24, zero34, h, h',
    Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,zero_smul,one_smul,
    neg_smul,zero_add,add_zero, sub_eq_add_neg]
  all_goals abel

private theorem vol03 (B : I → I → V) :
    volume B 0 3 = B 1 2 - B 2 1 := by
  have h : eps 0 3 1 2 = 1 := by rw [switch23 0 3 1 2, switch34 0 1 3 2, Hook.orientation, neg_neg]
  have h' : eps 0 3 2 1 = -1 := by rw [switch34, h]
  simp only [volume,Fin.sum_univ_four, zero12, zero13, zero14, zero23, zero24, zero34, h, h',
    Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,zero_smul,one_smul,
    neg_smul,zero_add,add_zero, sub_eq_add_neg]

private theorem vol23 (B : I → I → V) :
    volume B 2 3 = B 0 1 - B 1 0 := by
  have h : eps 2 3 0 1 = 1 := by rw [switch13 2 3 0 1, switch24 0 3 2 1, Hook.orientation, neg_neg]
  have h' : eps 2 3 1 0 = -1 := by rw [switch34, h]
  simp only [volume,Fin.sum_univ_four, zero12, zero13, zero14, zero23, zero24, zero34, h, h',
    Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,zero_smul,one_smul,
    neg_smul,zero_add,add_zero, sub_eq_add_neg]

private theorem vol31 (B : I → I → V) :
    volume B 3 1 = B 0 2 - B 2 0 := by
  have h : eps 3 1 0 2 = 1 := by rw [switch13 3 1 0 2, switch34 0 1 3 2, Hook.orientation, neg_neg]
  have h' : eps 3 1 2 0 = -1 := by rw [switch34, h]
  simp only [volume,Fin.sum_univ_four, zero12, zero13, zero14, zero23, zero24, zero34, h, h',
    Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,zero_smul,one_smul,
    neg_smul,zero_add,add_zero, sub_eq_add_neg]

private theorem vol12 (B : I → I → V) :
    volume B 1 2 = B 0 3 - B 3 0 := by
  have h : eps 1 2 0 3 = 1 := by rw [switch13 1 2 0 3, switch23 0 2 1 3, Hook.orientation, neg_neg]
  have h' : eps 1 2 3 0 = -1 := by rw [switch34, h]
  simp only [volume,Fin.sum_univ_four, zero12, zero13, zero14, zero23, zero24, zero34, h, h',
    Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,zero_smul,one_smul,
    neg_smul,zero_add,add_zero, sub_eq_add_neg]

private theorem cart_neg (f : Vec → V) (i : I) :
    cart (fun u => -f u) i = -cart f i := by
  unfold cart
  split_ifs <;> module

private theorem starSwap (o : Bool) (B : Vec → Vec → V)
    (h : ∀ u v, B u v = - B v u) (i j : I) :
    cart2 (hodge o B) i j = -cart2 (hodge o B) j i := by
  have hs (u v : Vec) : hodge o B u v = - hodge o B v u := by
    unfold hodge
    rw [h (u.1,v.2) (v.1,u.2),smul_neg]
  have k : (fun v u => hodge o B u v) = (fun v u => - hodge o B v u) := by
    funext v u
    exact hs u v
  unfold cart2
  rw [Cartesian.flip (hodge o B) i j]
  change cart (fun v => cart ((fun v u => hodge o B u v) v) i) j = _
  rw [k]
  simp only [cart_neg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  (M : PointMultiplet A V τ)

def raised (r s : I) : V :=
  (Hook.sg r : ℂ) • (Hook.sg s : ℂ) • partialField M r (cart (D1.J M) s)

private theorem cartDiff (i j : I) :
    cart2 (D1.exterior M) i j =
      partialField M i (cart (D1.J M) j) - partialField M j (cart (D1.J M) i) := by
  have aux (i j : I) :
      cart2 (fun u v => d M u (D1.J M v)) i j = partialField M i (cart (D1.J M) j) := by
    rw [partial_apply]
    simp only [cart2,map_cart]
  rw [← aux, ← aux]
  unfold cart2 D1.exterior
  simp only [Cartesian.sub]
  rw [Cartesian.flip (fun u v => d M v (D1.J M u)) i j]

theorem hodgeFormula (o : Bool) (i j : I) :
    cart2 (D1.hodge o (D1.exterior M)) i j =
      (sign o : ℂ) • volume (raised M) i j := by
  have he (u v : Vec) : D1.exterior M u v = -D1.exterior M v u := by simp [D1.exterior]
  obtain ⟨a,b,c,d₁,e₁,f⟩ := hodge_cart o (D1.exterior M) he
  have refl (l : I) : cart2 (D1.hodge o (D1.exterior M)) l l = 0 := by
    have h : (2:ℂ) • cart2 (D1.hodge o (D1.exterior M)) l l = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (starSwap o (D1.exterior M) he l l)
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have four : ∀ a : I, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl
  all_goals
    simp only [refl,volSelf,smul_zero,
      starSwap o (D1.exterior M) he 1 0,volSwap (raised M) 1 0,
      starSwap o (D1.exterior M) he 2 0,volSwap (raised M) 2 0,
      starSwap o (D1.exterior M) he 3 0,volSwap (raised M) 3 0,
      starSwap o (D1.exterior M) he 3 2,volSwap (raised M) 3 2,
      starSwap o (D1.exterior M) he 1 3,volSwap (raised M) 1 3,
      starSwap o (D1.exterior M) he 2 1,volSwap (raised M) 2 1,
      a,b,c,d₁,e₁,f,vol01,vol02,vol03,vol23,vol31,vol12,cartDiff,raised]
  all_goals
    norm_num [Hook.sg, show (2:I) ≠ 0 by decide,show (3:I) ≠ 0 by decide]
  all_goals module

private theorem outer (T : Vec → Vec → V) (i j k : I) :
    cart3 (fun u v w => d M u (T v w)) i j k =
      partialField M i (cart2 T j k) := by
  rw [partial_apply]
  simp only [cart3,cart2,map_cart]

theorem raw_cart (o : Bool) (κ : ℝ) (T : Vec → Vec → V) (i j k : I) :
    cart3 (raw M o κ T) i j k =
      partialField M i (cart2 T j k) +
        (coeff o κ : ℂ) • partialField M k ((sign o : ℂ) • volume (raised M) i j) := by
  rw [← hodgeFormula M, ← outer, ← outer]
  have rot := Cartesian.comp (fun u v w => d M u (D1.hodge o (D1.exterior M) v w)) j k i
  rw [← rot, ← Cartesian.comp (fun u v w => d M v (D1.hodge o (D1.exterior M) w u)) i j k]
  simp only [cart3,raw,Cartesian.add,Cartesian.sc]

#print axioms XuGap.DualTensor.hodgeFormula
#print axioms XuGap.DualTensor.raw_cart
end XuGap.DualTensor
