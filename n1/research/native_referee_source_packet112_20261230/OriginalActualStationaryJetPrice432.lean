import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Exact physical stationary curvature-jet inherited coefficient.
One or two marked fine curvatures use their actual coarse INPUT row,
never the reverse curvature column. The two measured End rows are
different and the only scalar factor is the original L^-1. -/
set_option maxHeartbeats 800000
namespace OriginalActualStationaryJetPrice
open scoped BigOperators
noncomputable section
variable {F C R B:Type*} [Fintype F] [Fintype C] [Fintype R] [Fintype B]
variable {a:ℕ}

def positiveMarkPull (d:F→F→(Fin a→R)→ℝ) (c:R→B→ℝ)
    (i j:F)(b:Fin a→B):ℝ :=
  ∑ r:Fin a→R,d i j r * ∏ t:Fin a,c (r t) (b t)

def positiveRightEnd (d:F→F→(Fin a→B)→ℝ) (e:F→C→ℝ)
    (i:F)(β:C)(b:Fin a→B):ℝ :=
  ∑ j:F,d i j b*e j β

def positiveLeftEnd (e:F→C→ℝ) (d:F→C→(Fin a→B)→ℝ)
    (α β:C)(b:Fin a→B):ℝ :=
  ∑ i:F,e i α*d i β b

def rowPrice {X Y U:Type*} [Fintype Y] [Fintype U]
    (d:X→Y→U→ℝ)(i:X):ℝ := ∑ j:Y,∑ u:U,d i j u

def colPrice {X Y U:Type*} [Fintype X] [Fintype U]
    (d:X→Y→U→ℝ)(j:Y):ℝ := ∑ i:X,∑ u:U,d i j u

omit [Fintype F] [Fintype C] [Fintype R] in
theorem actualMarkProduct (c:R→B→ℝ)(γ:ℝ)
    (hc:∀ r b,0≤c r b)(hrow:∀ r,∑ b:B,c r b≤γ)(r:Fin a→R):
    (∑ b:Fin a→B,∏ t:Fin a,c (r t) (b t))≤γ^a := by
  rw [←Fintype.prod_sum]
  calc
    _≤∏ _t:Fin a,γ := Finset.prod_le_prod
      (fun t _=>Finset.sum_nonneg (fun b _=>hc (r t) b))
      (fun t _=>hrow (r t))
    _=_:=by simp

omit [Fintype C] in
theorem actualMarkPull_row (d:F→F→(Fin a→R)→ℝ)(c:R→B→ℝ)
    (J γ:ℝ)(hγ:0≤γ)(hd:∀ i j r,0≤d i j r)(hc:∀ r b,0≤c r b)
    (hD:∀ i,rowPrice d i≤J)(hC:∀ r,∑ b:B,c r b≤γ)(i:F):
    rowPrice (positiveMarkPull d c) i≤J*γ^a := by
  unfold rowPrice positiveMarkPull
  calc
    _ = ∑ j:F,∑ r:Fin a→R,d i j r*(∑ b:Fin a→B,∏ t:Fin a,c (r t) (b t)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _≤∑ j:F,∑ r:Fin a→R,d i j r*γ^a := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum (fun r _=>mul_le_mul_of_nonneg_left
        (actualMarkProduct c γ hc hC r) (hd i j r))
    _=(rowPrice d i)*γ^a:=by unfold rowPrice; simp_rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hD i) (pow_nonneg hγ _)

omit [Fintype R] in
theorem actualRightEnd_row (d:F→F→(Fin a→B)→ℝ)(e:F→C→ℝ)
    (J f:ℝ)(hf:0≤f)(hd:∀ i j b,0≤d i j b)
    (hD:∀ i,rowPrice d i≤J)(hE:∀ j,∑ β:C,e j β≤f)(i:F):
    rowPrice (positiveRightEnd d e) i≤J*f := by
  unfold rowPrice positiveRightEnd
  calc
    _=∑ β:C,∑ j:F,∑ b:Fin a→B,d i j b*e j β:=by
      apply Finset.sum_congr rfl
      intro β _
      rw [Finset.sum_comm]
    _=∑ j:F,∑ β:C,∑ b:Fin a→B,d i j b*e j β:=by rw [Finset.sum_comm]
    _=∑ j:F,∑ b:Fin a→B,d i j b*(∑ β:C,e j β):=by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _≤∑ j:F,∑ b:Fin a→B,d i j b*f:=by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (hE j) (hd i j b))
    _=(rowPrice d i)*f:=by unfold rowPrice; simp_rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hD i) hf

omit [Fintype R] in
theorem actualLeftEnd_row (e:F→C→ℝ)(d:F→C→(Fin a→B)→ℝ)
    (J c:ℝ)(hJ:0≤J)(he:∀ i α,0≤e i α)
    (hD:∀ i,rowPrice d i≤J)(hE:∀ α,∑ i:F,e i α≤c)(α:C):
    rowPrice (positiveLeftEnd e d) α≤c*J := by
  unfold rowPrice positiveLeftEnd
  calc
    _=∑ β:C,∑ i:F,∑ b:Fin a→B,e i α*d i β b:=by
      apply Finset.sum_congr rfl
      intro β _
      rw [Finset.sum_comm]
    _=∑ i:F,∑ β:C,∑ b:Fin a→B,e i α*d i β b:=by rw [Finset.sum_comm]
    _=∑ i:F,e i α*rowPrice d i:=by
      apply Finset.sum_congr rfl
      intro i _
      unfold rowPrice
      simp_rw [Finset.mul_sum]
    _≤∑ i:F,e i α*J:=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hD i) (he i α))
    _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hE α) hJ

theorem actualInheritedJet_row (d:F→F→(Fin a→R)→ℝ)(c:R→B→ℝ)(e:F→C→ℝ)
    (J γ f b L:ℝ)(hJ:0≤J)(hγ:0≤γ)(hf:0≤f)(hL:0<L)
    (hd:∀ i j r,0≤d i j r)(hc:∀ r u,0≤c r u)(he:∀ i α,0≤e i α)
    (hD:∀ i,rowPrice d i≤J)(hC:∀ r,∑ u:B,c r u≤γ)
    (hEf:∀ i,∑ α:C,e i α≤f)(hEc:∀ α,∑ i:F,e i α≤b)(α:C):
    L⁻¹*rowPrice (positiveLeftEnd e (positiveRightEnd (positiveMarkPull d c) e)) α
      ≤L⁻¹*b*(J*γ^a)*f := by
  have h1:=actualMarkPull_row d c J γ hγ hd hc hD hC
  have h1pos (i j:F)(r:Fin a→B):0≤positiveMarkPull d c i j r:=by
    unfold positiveMarkPull
    exact Finset.sum_nonneg fun t _=>mul_nonneg (hd i j t)
      (Finset.prod_nonneg fun k _=>hc (t k) (r k))
  have h2:=actualRightEnd_row (positiveMarkPull d c) e (J*γ^a) f hf h1pos h1 hEf
  have h3:=actualLeftEnd_row e (positiveRightEnd (positiveMarkPull d c) e)
    (J*γ^a*f) b (by positivity) he h2 hEc α
  calc
    _≤L⁻¹*(b*(J*γ^a*f)):=mul_le_mul_of_nonneg_left h3 (by positivity)
    _=_:=by ring

def flipCoeff (d:F→F→(Fin a→R)→ℝ) (i j:F)(r:Fin a→R):ℝ:=d j i r

omit [Fintype C] [Fintype B] in
theorem actualPositive_flip (d:F→F→(Fin a→R)→ℝ)(c:R→B→ℝ)(e:F→C→ℝ)
    (α β:C)(b:Fin a→B):
    positiveLeftEnd e (positiveRightEnd (positiveMarkPull (flipCoeff d) c) e) β α b =
      positiveLeftEnd e (positiveRightEnd (positiveMarkPull d c) e) α β b := by
  unfold positiveLeftEnd positiveRightEnd
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change e j β*(positiveMarkPull d c i j b*e i α) =
    e i α*(positiveMarkPull d c i j b*e j β)
  ring

theorem actualInheritedJet_col (d:F→F→(Fin a→R)→ℝ)(c:R→B→ℝ)(e:F→C→ℝ)
    (J γ f b L:ℝ)(hJ:0≤J)(hγ:0≤γ)(hf:0≤f)(hL:0<L)
    (hd:∀ i j r,0≤d i j r)(hc:∀ r u,0≤c r u)(he:∀ i α,0≤e i α)
    (hD:∀ i,colPrice d i≤J)(hC:∀ r,∑ u:B,c r u≤γ)
    (hEf:∀ i,∑ α:C,e i α≤f)(hEc:∀ α,∑ i:F,e i α≤b)(β:C):
    L⁻¹*colPrice (positiveLeftEnd e (positiveRightEnd (positiveMarkPull d c) e)) β
      ≤L⁻¹*b*(J*γ^a)*f := by
  have hh : colPrice (positiveLeftEnd e (positiveRightEnd (positiveMarkPull d c) e)) β =
      rowPrice (positiveLeftEnd e (positiveRightEnd (positiveMarkPull (flipCoeff d) c) e)) β := by
    unfold colPrice rowPrice
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro u _
    exact (actualPositive_flip d c e α β u).symm
  rw [hh]
  exact actualInheritedJet_row (flipCoeff d) c e J γ f b L hJ hγ hf hL
    (fun i j r=>hd j i r) hc he hD hC hEf hEc β

def signedMarkPull (d:F→F→(Fin a→R)→ℂ) (c:R→B→ℂ)
    (i j:F)(b:Fin a→B):ℂ :=
  ∑ r:Fin a→R,d i j r * ∏ t:Fin a,c (r t) (b t)

def signedRightEnd (d:F→F→(Fin a→B)→ℂ)(e:F→C→ℂ)
    (i:F)(β:C)(b:Fin a→B):ℂ:=∑ j:F,d i j b*e j β

def signedLeftEnd (e:F→C→ℂ)(d:F→C→(Fin a→B)→ℂ)
    (α β:C)(b:Fin a→B):ℂ:=∑ i:F,star (e i α)*d i β b

omit [Fintype F] [Fintype C] [Fintype B] in
theorem actualSignedMark_dom (d:F→F→(Fin a→R)→ℂ)(c:R→B→ℂ)
    (D:F→F→(Fin a→R)→ℝ)(Cw:R→B→ℝ)
    (hd:∀ i j r,‖d i j r‖≤D i j r)(hc:∀ r b,‖c r b‖≤Cw r b)
    (i j:F)(b:Fin a→B):
    ‖signedMarkPull d c i j b‖≤positiveMarkPull D Cw i j b:=by
  unfold signedMarkPull positiveMarkPull
  calc
    _≤∑ r:Fin a→R,‖d i j r * ∏ t:Fin a,c (r t) (b t)‖:=norm_sum_le _ _
    _≤_:=by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_mul,norm_prod]
      apply mul_le_mul (hd i j r) _ (by positivity) ((norm_nonneg _).trans (hd i j r))
      exact Finset.prod_le_prod (fun t _=>norm_nonneg _) (fun t _=>hc (r t) (b t))

omit [Fintype R] [Fintype C] [Fintype B] in
theorem actualSignedRight_dom (d:F→F→(Fin a→B)→ℂ)(e:F→C→ℂ)
    (D:F→F→(Fin a→B)→ℝ)(E:F→C→ℝ)
    (hd:∀ i j b,‖d i j b‖≤D i j b)(he:∀ j β,‖e j β‖≤E j β)
    (i:F)(β:C)(b:Fin a→B):
    ‖signedRightEnd d e i β b‖≤positiveRightEnd D E i β b:=by
  unfold signedRightEnd positiveRightEnd
  calc
    _≤∑ j:F,‖d i j b*e j β‖:=norm_sum_le _ _
    _≤_:=Finset.sum_le_sum fun j _=>by
      rw [norm_mul]
      exact mul_le_mul (hd i j b) (he j β) (norm_nonneg _) ((norm_nonneg _).trans (hd i j b))

omit [Fintype R] [Fintype C] [Fintype B] in
theorem actualSignedLeft_dom (e:F→C→ℂ)(d:F→C→(Fin a→B)→ℂ)
    (E:F→C→ℝ)(D:F→C→(Fin a→B)→ℝ)
    (he:∀ i α,‖e i α‖≤E i α)(hd:∀ i β b,‖d i β b‖≤D i β b)
    (α β:C)(b:Fin a→B):
    ‖signedLeftEnd e d α β b‖≤positiveLeftEnd E D α β b:=by
  unfold signedLeftEnd positiveLeftEnd
  calc
    _≤∑ i:F,‖star (e i α)*d i β b‖:=norm_sum_le _ _
    _≤_:=Finset.sum_le_sum fun i _=>by
      rw [norm_mul,norm_star]
      exact mul_le_mul (he i α) (hd i β b) (norm_nonneg _) ((norm_nonneg _).trans (he i α))

omit [Fintype C] [Fintype B] in
theorem actualSignedInherited_dom (d:F→F→(Fin a→R)→ℂ)(c:R→B→ℂ)(e:F→C→ℂ)
    (D:F→F→(Fin a→R)→ℝ)(Cw:R→B→ℝ)(E:F→C→ℝ)
    (hd:∀ i j r,‖d i j r‖≤D i j r)(hc:∀ r b,‖c r b‖≤Cw r b)
    (he:∀ i α,‖e i α‖≤E i α)(α β:C)(b:Fin a→B):
    ‖signedLeftEnd e (signedRightEnd (signedMarkPull d c) e) α β b‖≤
      positiveLeftEnd E (positiveRightEnd (positiveMarkPull D Cw) E) α β b :=
  actualSignedLeft_dom e _ E _ he
    (fun i β b=>actualSignedRight_dom _ e _ E
      (fun i j b=>actualSignedMark_dom d c D Cw hd hc i j b) he i β b) α β b


/-- Physical actual slot labels, and true positive-oriented fine/coarse
curvatures with their actual adjoint color. -/
abbrev Slot (n:ℕ):=XuGap.ActualFiniteSU2OverlapU01.Slot n
abbrev CurvSlot (n:ℕ):= XuGap.ActualFiniteSU2OverlapU01.Site n ×
  {ij:Fin 4×Fin 4 // ij.1 < ij.2} × Fin 3

def physicalInherited (nf nc:ℕ) (a:ℕ) (L:ℝ)
    (d:Slot nf→Slot nf→(Fin a→CurvSlot nf)→ℂ)
    (c:CurvSlot nf→CurvSlot nc→ℂ)(e:Slot nf→Slot nc→ℂ)
    (α β:Slot nc)(b:Fin a→CurvSlot nc):ℂ :=
  ((L:ℂ)⁻¹)*signedLeftEnd e (signedRightEnd (signedMarkPull d c) e) α β b

theorem actualPhysicalHighestJet_price (nf nc a:ℕ)(L t J K H:ℝ)
    (ht:0<t)(hL:L=t^2)(hJ:0≤J)(hK:0≤K)(hH:0≤H)
    (d:Slot nf→Slot nf→(Fin a→CurvSlot nf)→ℂ)
    (c:CurvSlot nf→CurvSlot nc→ℂ)(e:Slot nf→Slot nc→ℂ)
    (D:Slot nf→Slot nf→(Fin a→CurvSlot nf)→ℝ)
    (Cw:CurvSlot nf→CurvSlot nc→ℝ)(E:Slot nf→Slot nc→ℝ)
    (hd:∀ i j r,‖d i j r‖≤D i j r)(hc:∀ r b,‖c r b‖≤Cw r b)
    (he:∀ i α,‖e i α‖≤E i α)
    (hDr:∀ i,rowPrice D i≤J)(hDc:∀ j,colPrice D j≤J)
    (hC:∀ r,∑ b:CurvSlot nc,Cw r b≤K/L^2)
    (hEf:∀ i,∑ α:Slot nc,E i α≤H/t^3)
    (hEc:∀ α,∑ i:Slot nf,E i α≤H*t^5)(α:Slot nc):
    (rowPrice (fun i j b=>‖physicalInherited nf nc a L d c e i j b‖) α ≤ H^2*J*(K/L^2)^a)
    ∧ (colPrice (fun i j b=>‖physicalInherited nf nc a L d c e i j b‖) α ≤ H^2*J*(K/L^2)^a) := by
  have hLp:0<L:=by rw [hL]; positivity
  have hd':∀ i j r,0≤D i j r:=fun i j r=>(norm_nonneg _).trans (hd i j r)
  have hc':∀ r b,0≤Cw r b:=fun r b=>(norm_nonneg _).trans (hc r b)
  have he':∀ i α,0≤E i α:=fun i α=>(norm_nonneg _).trans (he i α)
  let P:=positiveLeftEnd E (positiveRightEnd (positiveMarkPull D Cw) E)
  have hdom (i j:Slot nc)(b:Fin a→CurvSlot nc):
      ‖physicalInherited nf nc a L d c e i j b‖≤L⁻¹*P i j b := by
    unfold physicalInherited
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hLp.le]
    exact mul_le_mul_of_nonneg_left
      (actualSignedInherited_dom d c e D Cw E hd hc he i j b) (by positivity)
  have hnum : L⁻¹*(H*t^5)*(J*(K/L^2)^a)*(H/t^3)=H^2*J*(K/L^2)^a := by
    rw [hL]
    field_simp [ht.ne']
  constructor
  · calc
      _≤L⁻¹*rowPrice P α:=by
        unfold rowPrice
        simp_rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun b _=>hdom α i b
      _≤_:=by
        rw [←hnum]
        exact actualInheritedJet_row D Cw E J (K/L^2) (H/t^3) (H*t^5) L
          hJ (by positivity) (by positivity) hLp hd' hc' he' hDr hC hEf hEc α
  · calc
      _≤L⁻¹*colPrice P α:=by
        unfold colPrice
        simp_rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun b _=>hdom i α b
      _≤_:=by
        rw [←hnum]
        exact actualInheritedJet_col D Cw E J (K/L^2) (H/t^3) (H*t^5) L
          hJ (by positivity) (by positivity) hLp hd' hc' he' hDc hC hEf hEc α

end
end OriginalActualStationaryJetPrice
#print axioms OriginalActualStationaryJetPrice.actualMarkProduct
#print axioms OriginalActualStationaryJetPrice.actualMarkPull_row
#print axioms OriginalActualStationaryJetPrice.actualRightEnd_row
#print axioms OriginalActualStationaryJetPrice.actualLeftEnd_row
#print axioms OriginalActualStationaryJetPrice.actualInheritedJet_row
#print axioms OriginalActualStationaryJetPrice.actualPositive_flip
#print axioms OriginalActualStationaryJetPrice.actualInheritedJet_col
#print axioms OriginalActualStationaryJetPrice.actualSignedMark_dom
#print axioms OriginalActualStationaryJetPrice.actualSignedRight_dom
#print axioms OriginalActualStationaryJetPrice.actualSignedLeft_dom
#print axioms OriginalActualStationaryJetPrice.actualSignedInherited_dom
#print axioms OriginalActualStationaryJetPrice.actualPhysicalHighestJet_price
