import TargetReconstruction.Twisted.SignedLinks

/-! The mixed heat coefficients are Gram products with signed rows on the middle plane. -/

namespace TargetReconstruction.Step05.SignedCross
open Paper Matrix HeatLinks HeatCross SignedLinks
open HeatBlocks hiding past
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ+} {k : ℕ}

def τ (c w : Bool) : ℂ := if w then 1 else if c then 1 else -1

lemma real_τ (c w : Bool) : conj (τ c w) = τ c w := by unfold τ; split_ifs <;> simp

def rowV (c : Bool) (A : F N) (d : Index N) (p : Component N × Bool) :=
  τ c d.1 * v A d p

private lemma rowsV (c d : Bool) (A B : F N) (x : Site N) (hx : past x) (s a l)
    (y : Site N) (t b r) :
    (∑ e : Subtype (active (N:=N)), conj (rowV c A e ((x,s,a),l)) * rowV d B e ((y,t,b),r)) =
      τ c false * τ d false * pair A B x a y b false * gram false s t l r +
        pair A B x a y b true * gram true s t l r := by
  trans ∑ e : Index N, conj (rowV c A e ((x,s,a),l)) * rowV d B e ((y,t,b),r)
  · rw [← Fintype.sum_subtype_add_sum_subtype active]
    symm; rw [add_eq_left]
    exact Finset.sum_eq_zero fun e _ => by simp only [rowV,vanish A _ e.property x hx,
      mul_zero,map_zero,zero_mul]
  · have term (e : Index N) :
        conj (rowV c A e ((x,s,a),l)) * rowV d B e ((y,t,b),r) =
        τ c e.1 * τ d e.1 * (conj (v A e ((x,s,a),l)) * v B e ((y,t,b),r)) := by
      rw [rowV,rowV,map_mul,real_τ]; ring
    simp only [term,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.mul_sum,contract]
    rw [show τ c true = 1 from rfl,show τ d true = 1 from rfl]
    ring

variable (f : Fin 4 → Bool) (c d : Bool)
  {U : Fin k → Fin k → F N} {X : Fin k → F N}
  (e : Even N.val) (g : Glued U X) (i j : Fin k)
  {x y : Site N} (hx : past x) (hy : past y)

include e g hx hy in
lemma crossingV (a b : Fin 3) :
    let A := op (Function.update f 3 (c == d)) (U i j)
    let m := τ c false * τ d false * pair (X i) (X j) x a y b false
    let w := pair (X i) (X j) x a y b true
    block A (R x) a y b = band 3 (-m) w ∧ block A y b (R x) a = band 3 w (-m) := by
  let F' := Function.update f 3 (c == d)
  have mid' : link F' (U i j) 3 (R x) a y b =
      -(τ c false * τ d false * pair (X i) (X j) x a y b false) := by
    rw [link,← mul_neg,← edge_mid e g i j hx hy]
    by_cases h : R x + unitStep 3 = y
    · cases c <;> cases d <;> simp [F',τ,(mid e hx hy h).2]
    · simp [edge,h]
  have wrap' : link F' (U i j) 3 y b (R x) a = pair (X i) (X j) x a y b true := by
    rw [link,← edge_wrap e g i j hx hy]
    by_cases h : y + unitStep 3 = R x
    · simp [(wrap e hx hy h).2]
    · simp [edge,h]
  have n : R x ≠ y := fun h => (side e x).mp (h.symm ▸ hy) hx
  simp only [blocks,n,Ne.symm n,false_and,if_false,zero_add]
  constructor <;> rw [Finset.sum_eq_single 3,mid',wrap']
  all_goals simp
  all_goals
    intro z hz
    obtain ⟨l,r⟩ := noSpace e hx hy hz (U i j) a b
    simp [link,l,r,band]

include e g in
lemma mixedV (p q : T (P (N:=N))) :
    let A := op (Function.update f 3 (c == d)) (U i j)
    sign phase p * (kernel (onSpin chargeConj) A (negIdx mirror p) (pos q) -
      kernel (onSpin chargeConj) A (pos q) (negIdx mirror p)) =
      ∑ z : Subtype (active (N:=N)), conj (rowV c (X i) z (pos p)) * rowV d (X j) z (pos q) := by
  rcases p with ⟨⟨⟨x,s,a⟩,hx⟩,l⟩
  rcases q with ⟨⟨⟨y,t,b⟩,hy⟩,r⟩
  obtain ⟨u,z⟩ := crossingV f c d e g i j hx hy a b
  let m := τ c false * τ d false * pair (X i) (X j) x a y b false
  have hm : conj (-m) = -m := by simp only [m,map_neg,map_mul,real_τ,real_pair]
  have hw := real_pair (X i) (X j) x a y b true
  dsimp only [sign,phase,negIdx,mirror,pos]
  rw [entry,entry,u,z,band_adj hm hw,band_adj hw hm,HeatCross.spin,rowsV _ _ _ _ x hx]

end
end TargetReconstruction.Step05.SignedCross
