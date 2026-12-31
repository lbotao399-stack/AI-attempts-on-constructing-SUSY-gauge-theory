import ActualOriginalCurrentEquationBareRead
import XuGap.EquationDeletions
import XuGap.Sprint01ChargeSelection
import XuGap.FockWords

/-! Exact original E1 centered field equation, before estimates.
All phase conversions are literal full-word factors.
The physical plus/minus selection uses existing modulo-four
native charge theorem and actual index-divisibility witness on
the admitted original physical regulator. This does not assume
an independent signed coefficient with a zero row. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01 XuGap.Measured
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

/-- Literal local plus field row of the first equation BEFORE
the projected DX factor. The CurvatureSpin has true physical
T_a and plus-to-plus gamma(F) entries. -/
def originalE1BeforeD (h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Test (Slot n):=
  fun i=>if i.1=x ∧ i.2.1.val<2 then
    (2/((h*t:ℝ):ℂ))*curvatureSpin U x i.2.2 (originalPlusIndex α) i.2.1 else 0

def originalE1FullD (h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Test (Slot n):=
  originalE1BeforeD h t U x α ᵥ* overlap U

theorem originalE1FullD_apply (h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)(i:Slot n):
    originalE1FullD h t U x α i=
      (2/((h*t:ℝ):ℂ))*
        ∑ a:Fin 3,∑ b:Fin 2,
          curvatureSpin U x a (originalPlusIndex α) (originalPlusIndex b)*
            overlap U (x,originalPlusIndex b,a) i:=by
  unfold originalE1FullD Matrix.vecMul dotProduct
  simp_rw [Fintype.sum_prod_type,originalE1BeforeD]
  simp [Fin.sum_univ_four,Fin.sum_univ_two,originalPlusIndex,
    Finset.mul_sum,Finset.sum_add_distrib,mul_assoc]
  rw [Finset.sum_comm]
  ring

theorem originalE1Row_isNegativeProjection
    (h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)(i:Slot n):
    originalE1Row h t U x α i=
      if originalMinusSlot i then originalE1FullD h t U x α i else 0:=by
  rw [originalE1FullD_apply]
  rfl

/-- Exact complete deletion from the native centered field equation.
Since C⁻¹=−C, row (1−D)C is exactly (D−1)C⁻¹.
The first local term C vanishes only when actual follower rows
are absent on the local supporting site; keep the true nonlocal
D kernel and its physical source labels for the later bound. -/
theorem originalE1FullD_delete (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (W:Bra (Slot n))(hu:gaugeDensity β U≠0):
    centeredField U (gen (originalE1FullD h t U x α)*W)=
      centeredField U (leftErase
        (originalE1BeforeD h t U x α ᵥ* ((1-overlap U)*charge)) W):=by
  exact (center_equation hu (originalE1BeforeD h t U x α)).prepend W

/-- One actual full field-order word equals its native occupied
matrix element times i^k, not source order or extra phase per
carried singleton/triple occurrence. Existing native centered
field/read and ordered-action identities prove this directly. -/
theorem originalCenteredFieldMatrixElement (e:Even n)(U:Config n)
    {k:ℕ}(f:Fin k→Test (Slot n)):
    centeredField U (blade f)=
      Complex.I^k*fockForm (reference n)
        (actWord (slotX n) (List.ofFn f) (original U)):=by
  rw [reference_bra e,ordered_action _ charge slotX_apply,List.length_ofFn,
    ←mul_assoc,←mul_pow,mul_neg,Complex.I_mul_I,neg_neg,one_pow,one_mul]
  exact centered_read U f

theorem originalCenteredSlotWordZero
    (r:XuGap.ActualU1FiniteRegulator)(U:r.gaugeConfig)
    (hu:gaugeDensity r.beta U≠0)(hν:(4:ℤ)∣indexValue r U)
    (l:List r.slots)(hc:¬(4:ℤ)∣degree l):
    centeredField U (letters (l.map unitRow))=0:=by
  rw [letters_blade]
  let f:Fin l.length→Test r.slots:=fun i=>unitRow (l.get i)
  change centeredField U (blade f)=0
  rw [originalCenteredFieldMatrixElement r.geometry.even U f]
  have hh:List.ofFn f=l.map unitRow:=by
    simp [f,List.ofFn_get,List.ofFn_map]
  rw [hh,show actWord (slotX r.geometry.n) (l.map unitRow)=word l from rfl]
  simp [unmarkedVanish r U hu hν l hc]

/-- The omitted plus contribution is exactly zero for a
physical follower of charge +1 modulo four. On actual unmarked
original index support this follows by the same charge selection,
not by simply projecting the nonlocal D kernel. -/
theorem originalE1ProjectedDelete
    (r:XuGap.ActualU1FiniteRegulator)(U:r.gaugeConfig)
    (h t:ℝ)(x:Site r.geometry.n)(α:Fin 2)(l:List r.slots)
    (hu:gaugeDensity r.beta U≠0)(hν:(4:ℤ)∣indexValue r U)
    (hc:∀i:r.slots,¬originalMinusSlot i→¬(4:ℤ)∣degree (i::l)):
    originalE1Read r.beta h t U x α (letters (l.map unitRow))=
      gaugeFactor r.beta U*centeredField U
        (leftErase (originalE1BeforeD h t U x α ᵥ* ((1-overlap U)*charge))
          (letters (l.map unitRow))):=by
  let g:=originalE1FullD h t U x α
  have hz: centeredField U
      (gen (fun i=>if originalMinusSlot i then 0 else g i)*
        letters (l.map unitRow))=0:=by
    rw [←axis_expand (fun i:r.slots=>if originalMinusSlot i then 0 else g i)]
    simp only [gen,map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,map_smul,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi:originalMinusSlot i
    · simp [hi]
    · have he:=originalCenteredSlotWordZero r U hu hν (i::l) (hc i (by simpa [hi]))
      change centeredField U (gen (unitRow i)*letters (l.map unitRow))=0 at he
      simp [hi,axis,unitRow,he]
  have heq:g=originalE1Row h t U x α+
      (fun i=>if originalMinusSlot i then 0 else g i):=by
    funext i
    rw [Pi.add_apply,originalE1Row_isNegativeProjection]
    by_cases hi:originalMinusSlot i <;> simp [hi,g]
  have hd:=originalE1FullD_delete r.beta h t U x α (letters (l.map unitRow)) hu
  change centeredField U (gen g*letters (l.map unitRow))=_ at hd
  rw [heq,map_add,add_mul,map_add,hz,add_zero] at hd
  simp [originalE1Read,originalE1Bra,hd]

theorem originalE1PlusForbidden (l:List (Slot n))
    (hc:(4:ℤ)∣(degree l-1))(i:Slot n)(hi:¬originalMinusSlot i):
    ¬(4:ℤ)∣degree (i::l):=by
  have hsign:signAt i=1:=by
    unfold signAt originalMinusSlot at *
    simp only [Bool.not_eq_true,decide_eq_false_iff_not] at hi
    have hlt:i.2.1.val<2:=lt_of_not_ge hi
    simp [hlt]
  rw [show degree (i::l)=signAt i+degree l from rfl,hsign]
  omega

theorem originalE1ProjectedDeleteCharge
    (r:XuGap.ActualU1FiniteRegulator)(U:r.gaugeConfig)
    (h t:ℝ)(x:Site r.geometry.n)(α:Fin 2)(l:List r.slots)
    (hu:gaugeDensity r.beta U≠0)(hν:(4:ℤ)∣indexValue r U)
    (hc:(4:ℤ)∣(degree l-1)):
    originalE1Read r.beta h t U x α (letters (l.map unitRow))=
      gaugeFactor r.beta U*centeredField U
        (leftErase (originalE1BeforeD h t U x α ᵥ* ((1-overlap U)*charge))
          (letters (l.map unitRow))):=
  originalE1ProjectedDelete r U h t x α l hu hν (originalE1PlusForbidden l hc)

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.originalE1FullD_delete
#print axioms XuGap.ActualMicroscopicRowsU01.originalCenteredSlotWordZero
