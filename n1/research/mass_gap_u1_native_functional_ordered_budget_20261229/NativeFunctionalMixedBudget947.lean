import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap.NativeFunctionalMixedBudget947
noncomputable section
open scoped BigOperators

/-- Original Functional (5) has one complete marked factor in
each partition. The owner is an actual unique block, so its
smallness multiplies once, including zero. -/
theorem unique_owner_product {L:Type*} [DecidableEq L]
    (P:Finset L) (owner:L) (ho:owner∈P) (δ:ℝ) (f:L→ℝ):
    (∏ j∈P,(if j=owner then δ*f j else f j))=δ*(∏ j∈P,f j):=by
  have hI : insert owner (P.erase owner)=P:=Finset.insert_erase ho
  have hf:(∏ j∈P,f j)=f owner*(∏ j∈P.erase owner,f j):=by
    calc
      _=(∏ j∈insert owner (P.erase owner),f j):=by rw [hI]
      _=_:=Finset.prod_insert (Finset.not_mem_erase _ _)
  have hrest:(∏ j∈P.erase owner,(if j=owner then δ*f j else f j))=∏ j∈P.erase owner,f j:=by
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  calc
    _=(∏ j∈insert owner (P.erase owner),(if j=owner then δ*f j else f j)):=by rw [hI]
    _=δ*f owner*(∏ j∈P.erase owner,f j):=by
      rw [Finset.prod_insert (Finset.not_mem_erase _ _),if_pos rfl,hrest]
    _=_:=by rw [hf];ring

/-- Actual normalized comparison cost on a mixed set, after all
proper partition inputs and absolute scalar emissions have been
bounded at the step with the same single marked δ. The exponentially
small geometric separation is paid before propagating downward. -/
theorem mixed_step (c R R' B P D D' δ:ℝ) (hc:0<c) (hR:3≤c*R)
    (hGrow:R≤R') (hB:0≤B) (_hP:0≤P) (hδ:0≤δ)
    (hBExp:B≤Real.exp (c*R/8)) (hPExp:B*P≤Real.exp (c*R/8))
    (hD':D'≤δ*Real.exp (-c*R'/2))
    (hD:D≤Real.exp (-c*R)*B*(D'+δ*P)):
    D≤δ*Real.exp (-c*R/2):=by
  have hR' :0≤R':=by
    by_contra hn
    have hneg:=mul_neg_of_pos_of_neg hc (lt_of_not_ge hn)
    nlinarith [mul_le_mul_of_nonneg_left hGrow hc.le]
  have he':Real.exp (-c*R'/2)≤1:=Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le hR'])
  have hb':B*D'≤δ*Real.exp (c*R/8):=by
    have h1:=mul_le_mul_of_nonneg_left hD' hB
    have h2:=mul_le_mul_of_nonneg_right hBExp (show 0≤δ*Real.exp (-c*R'/2) by positivity)
    have h3:=mul_le_mul_of_nonneg_left he' (show 0≤Real.exp (c*R/8)*δ by positivity)
    nlinarith only [h1,h2,h3]
  have hbP:B*(δ*P)≤δ*Real.exp (c*R/8):=by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hPExp hδ
  have hmain:D≤δ*2*Real.exp (-(7*c*R)/8):=by
    have hx:B*(D'+δ*P)≤2*δ*Real.exp (c*R/8):=by rw [mul_add];linarith only [hb',hbP]
    have h : D≤Real.exp (-c*R)*(2*δ*Real.exp (c*R/8)) :=
      hD.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _))
    calc
      _≤Real.exp (-c*R)*(2*δ*Real.exp (c*R/8)):=h
      _=δ*2*(Real.exp (-c*R)*Real.exp (c*R/8)):=by ring
      _=_:=by rw [←Real.exp_add];congr 2;ring
  have h2:2≤Real.exp (3*c*R/8):=by linarith [Real.add_one_le_exp (3*c*R/8)]
  calc
    _≤δ*2*Real.exp (-(7*c*R)/8):=hmain
    _≤δ*Real.exp (3*c*R/8)*Real.exp (-(7*c*R)/8):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hδ) (Real.exp_nonneg _)
    _=_:=by rw [mul_assoc,←Real.exp_add];congr 2;ring

theorem mixed_terminal (c δ:ℝ) (R B P D:ℕ→ℝ) (N:ℕ) (hc:0<c) (hδ:0≤δ)
    (hR:∀s≤N,3≤c*R s) (hGrow:∀s<N,R s≤R (s+1))
    (hB:∀s<N,0≤B s) (hP:∀s<N,0≤P s)
    (hBExp:∀s<N,B s≤Real.exp (c*R s/8))
    (hPExp:∀s<N,B s*P s≤Real.exp (c*R s/8))
    (hstep:∀s<N,D s≤Real.exp (-c*R s)*B s*(D (s+1)+δ*P s))
    (hend:D N≤δ*Real.exp (-c*R N/2)):
    ∀s≤N,D s≤δ*Real.exp (-c*R s/2):=by
  intro s hs
  induction h:N-s generalizing s with
  | zero=>
    have he:s=N:=by omega
    simpa [he] using hend
  | succ m ih=>
    have hlt:s<N:=by omega
    have hs':s+1≤N:=by omega
    exact mixed_step c (R s) (R (s+1)) (B s) (P s) (D s) (D (s+1)) δ hc (hR s hs)
      (hGrow s hlt) (hB s hlt) (hP s hlt) hδ
      (hBExp s hlt) (hPExp s hlt) (ih (s+1) hs' (by omega)) (hstep s hlt)

end
end XuGap.NativeFunctionalMixedBudget947
#print axioms XuGap.NativeFunctionalMixedBudget947.unique_owner_product
#print axioms XuGap.NativeFunctionalMixedBudget947.mixed_step
#print axioms XuGap.NativeFunctionalMixedBudget947.mixed_terminal

