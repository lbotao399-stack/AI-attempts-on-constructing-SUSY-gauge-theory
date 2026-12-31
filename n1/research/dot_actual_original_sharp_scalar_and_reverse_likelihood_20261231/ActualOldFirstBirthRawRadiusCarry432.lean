import ActualOldFirstBirthPhysicalRawJointMass432

/-! Original first physical raw mark degree and radius carry:
r=h*s+2√b ≤rho≤h (literal original selected radius), so
common positive raw local weighted price pays r^degree.
True p-dependent whole K mass remains one joint sum. A
uniform K envelope may be used ONLY as explicit receipt.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948 OriginalActualCompletePathMatrix948
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{k J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (follower:List (Slot N.val))(which:Bool)
local notation "Q" => ActualOldFirstFiniteAdmittedLabel432 (k:=k)(J:=J) D R follower which
local instance : Fintype Q:=Fintype.ofFinite Q

theorem actualOldFirstBirthRawRadiusCarry432
    (U0:Config N.val)(β h t τ Ccollar r ρ:ℝ)
    (hr:0≤r)(hR:r≤ρ)(hρ:ρ≤h)
    (hRaw:∀p:Q,0≤actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p.val)
    (kPrice:Q→Basis→ℝ)(hK:∀p A,0≤kPrice p A):
    (∑p:Q,actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p.val*
      r^(actualOldFirstSelectedMarkDegree432 D R follower which p)*
      (∑A:Basis,r^A.card*kPrice p A))≤
    ∑p:Q,actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p.val*
      h^(actualOldFirstSelectedMarkDegree432 D R follower which p)*
      (∑A:Basis,ρ^A.card*kPrice p A):=by
  classical
  apply Finset.sum_le_sum
  intro p _
  have hR0:0≤ρ:=hr.trans hR
  have h1:r^(actualOldFirstSelectedMarkDegree432 D R follower which p)≤
      h^(actualOldFirstSelectedMarkDegree432 D R follower which p):=
    pow_le_pow_left₀ hr (hR.trans hρ) _
  have h2:(∑A:Basis,r^A.card*kPrice p A)≤∑A:Basis,ρ^A.card*kPrice p A:=
    Finset.sum_le_sum fun A _=>mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr hR _) (hK p A)
  have hSum:0≤∑A:Basis,r^A.card*kPrice p A:=
    Finset.sum_nonneg fun A _=>mul_nonneg (pow_nonneg hr _) (hK p A)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (hRaw p)) h2 hSum
    (mul_nonneg (hRaw p) (pow_nonneg (hR0.trans hρ) _))

/-- Only if a genuine common final K weighted basis bound
holds across every actual raw mark p, may it be moved out.
Otherwise retain the previous joint bound, especially for
the actual exceptional derivative replacement. -/
theorem actualOldFirstBirthRawRadiusUniformK432
    (U0:Config N.val)(β h t τ Ccollar ρ Kcap:ℝ)
    (hh:0≤h)(hρ:0≤ρ)(hCap:0≤Kcap)
    (hRaw:∀p:Q,0≤actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p.val)
    (kPrice:Q→Basis→ℝ)(hK:∀p:Q,(∑A:Basis,ρ^A.card*kPrice p A)≤Kcap):
    (∑p:Q,actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p.val*
      h^(actualOldFirstSelectedMarkDegree432 D R follower which p)*
      (∑A:Basis,ρ^A.card*kPrice p A))≤
      (∑p:Q,actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p.val*
        h^(actualOldFirstSelectedMarkDegree432 D R follower which p))*Kcap:=by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_left (hK p)
    (mul_nonneg (hRaw p) (pow_nonneg hh _))

end
end Step17Source.Occupied.Marked
