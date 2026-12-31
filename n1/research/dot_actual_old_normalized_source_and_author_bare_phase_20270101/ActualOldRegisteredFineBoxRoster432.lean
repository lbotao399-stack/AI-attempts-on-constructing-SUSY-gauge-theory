import ActualOldRegisteredCoarseBoundaryChord432
import OriginalActualCenteredCellLabelCount851
import OriginalActualCoarseBoxColumnCount851

/-! Actual enlarged physical fine Box used in original (10.5).
Retain all true fine positive faces whose centered parent is
within the fixed coarse radius. Its read roster is a finite
physical set, not a count of translated path occurrences.
The actual lifted rectangle estimate must register within
this envelope (with its physical finite overlap constant).
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualCenteredCellLabelCount851 XuGap.ActualOwnerAnchorCount851
  XuGap.ActualCoarseBoxColumnCount851 XuGap.ActualAffectedCoarseBoxPrice851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val

def actualOldRegisteredFineBox432(L R:ℕ)(q:C):Finset F:=
  Finset.univ.filter (fun p=>nativeSupDist (nativeCenteredParent (m:=M.val) L p.1)
    (toNativeSite q.1)≤R)

theorem actualOldRegisteredFineBoxParent432(L R:ℕ)(q:C)(p:F)
    (hp:p∈actualOldRegisteredFineBox432 L R q):
    nativeCenteredParent (m:=M.val) L p.1∈actualSiteBall R (toNativeSite q.1):=by
  have h:= (Finset.mem_filter.mp hp).2
  rw [nativeSupSymm] at h
  exact distInBall R _ _ h

/-- Centered parent + true fine offset + actual sorted face
plane inject the roster into one physical L⁴ fiber per
coarse ball site, with just six face orientations. -/
theorem actualOldRegisteredFineBoxCard432(L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(q:C):
    (actualOldRegisteredFineBox432 (N:=N) L R q).card≤6*L^4*(2*R+1)^4:=by
  classical
  let A:=actualOldRegisteredFineBox432 (N:=N) L R q
  let e:F→NativeSite M.val×((Fin 4→Fin L)×HistTwo):=
    fun p=>(nativeCenteredParent (m:=M.val) L p.1,(nativeChildOffset L hL p.1,p.2))
  have he:Function.Injective e:=by
    intro p q hp
    apply Prod.ext
    · apply nativeCenteredDigitInjective L hL hNM
      exact Prod.ext (congrArg Prod.fst hp) (congrArg (fun w=>w.2.1) hp)
    · exact congrArg (fun w=>w.2.2) hp
  have hsub:A.image e⊆(actualSiteBall R (toNativeSite q.1)).product Finset.univ:=by
    intro w hw
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hw
    exact Finset.mem_product.mpr ⟨actualOldRegisteredFineBoxParent432 L R q p hp,
      Finset.mem_univ _⟩
  have h6:Fintype.card HistTwo=6:=by decide
  rw [←Finset.card_image_of_injective A he]
  calc
    _≤((actualSiteBall R (toNativeSite q.1)).product
      (Finset.univ:Finset ((Fin 4→Fin L)×HistTwo))).card:=Finset.card_le_card hsub
    _=(actualSiteBall R (toNativeSite q.1)).card*(L^4*6):=by
      simp [Finset.card_product,Fintype.card_pi,h6]
    _≤_:=by
      have h:=Nat.mul_le_mul_right (L^4*6) (ballCard R (toNativeSite q.1))
      simpa [mul_comm,mul_left_comm,mul_assoc] using h

/-- Actual row coefficient k times physical fine Box count.
At k=C_J/L² this is the original O_J(L²) row, without an
additional alias or signed-channel multiplicity. -/
theorem actualOldRegisteredFineBoxRow432
    (L R:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(k:ℝ)(hk:0≤k)(z:C×Fin 3):
    ∑p:F,|fineBoxCoef (actualOldRegisteredFineBox432 L R) k p z|≤
      k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4):=by
  classical
  have hc:=actualOldRegisteredFineBoxCard432 (N:=N) L R hL hNM z.1
  have hc':((actualOldRegisteredFineBox432 (N:=N) L R z.1).card:ℝ)≤
      6*(L:ℝ)^4*(2*(R:ℝ)+1)^4:=by exact_mod_cast hc
  unfold fineBoxCoef
  simp only [apply_ite abs,abs_of_nonneg hk,abs_zero,←Finset.sum_filter]
  rw [show (Finset.univ.filter (fun p:F=>p∈actualOldRegisteredFineBox432 L R z.1))=
    actualOldRegisteredFineBox432 L R z.1 by ext p; simp]
  simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using mul_le_mul_of_nonneg_left hc' hk

end Step17Source.Occupied.Marked
