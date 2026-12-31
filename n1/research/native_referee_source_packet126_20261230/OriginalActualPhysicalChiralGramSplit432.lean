import OriginalActualPhysicalPartnerBasis432

namespace ActualU08RosterHeightCap432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge U08Rect OriginalActualPairedGram432
noncomputable section
variable {n:ℕ} {p q:ℕ}

/-- The original literal spin-J partner preserves the actual Weyl type.
The conjugation and chirality relation are transported before any Gram
estimate, rather than inferred from artificial spectral labels. -/
theorem actualPhysicalPartnerChirality (F:Matrix (Fin p) (Slot n) ℂ)(s:ℂ)
    (hs:star s=s)(hF:F*(chir:Op n)=s • F)
    (hreal:(chir:Op n).map star=chir)
    (hJ:(liftSpin spinJ:Op n)*(chir:Op n)=(chir:Op n)*liftSpin spinJ):
    physicalPartnerRows F*(chir:Op n)=s • physicalPartnerRows F:=by
  classical
  have hr:∀ x y : Slot n, (starRingEnd ℂ) ((chir:Op n) x y)=(chir:Op n) x y:=by
    intro x y
    simpa only [Complex.star_def, Matrix.map_apply] using congrArg (fun X:Op n=>X x y) hreal
  have hs':(starRingEnd ℂ) s=s:=by simpa only [Complex.star_def] using hs
  have hb:∀ i:Fin p,∀ y:Slot n,
      (∑ x:Slot n,star (F i x)*(chir:Op n) x y)=s * star (F i y):=by
    intro i y
    have hh:=congrArg (fun X:Matrix (Fin p) (Slot n) ℂ=>X i y) hF
    change (∑ x:Slot n,F i x*(chir:Op n) x y)=s*F i y at hh
    have hh':=(congrArg (starRingEnd ℂ) hh)
    simp only [map_sum,map_mul,hr,hs'] at hh'
    simpa only [Complex.star_def] using hh'
  ext ⟨i,b⟩ j
  cases b
  · have hh:=congrArg (fun X:Matrix (Fin p) (Slot n) ℂ=>X i j) hF
    simpa [physicalPartnerRows,Matrix.mul_apply] using hh
  · have he:(physicalPartnerRows F*(chir:Op n)) (i,true) j=
        ((F.map star)*(liftSpin spinJ:Op n)*(chir:Op n)) i j:=by
      simp [physicalPartnerRows,Matrix.mul_apply]
    rw [he,Matrix.mul_assoc,hJ,←Matrix.mul_assoc]
    change (∑ y:Slot n,(∑ x:Slot n,star (F i x)*(chir:Op n) x y)*(liftSpin spinJ:Op n) y j)=
      s*∑ y:Slot n,star (F i y)*(liftSpin spinJ:Op n) y j
    simp_rw [hb i]
    simp only [Finset.mul_sum,mul_assoc]

/-- Same physical retained positive/negative Weyl rows and their literal
spin-J pairs, tested against the actual squared spectral K. Under its
ordinary chirality commutator, no cross-chiral entry survives even at a
singular Gram. This replaces a block-pairing assumption by exact algebra. -/
theorem actualPhysicalChiralCrossZero (Fplus:Matrix (Fin p) (Slot n) ℂ)
    (Fminus:Matrix (Fin q) (Slot n) ℂ)(K2:Op n)
    (hplus:physicalPartnerRows Fplus*(chir:Op n)=physicalPartnerRows Fplus)
    (hminus:physicalPartnerRows Fminus*(chir:Op n)= -physicalPartnerRows Fminus)
    (hchir:(chir:Op n)ᴴ=chir)
    (hcomm:(chir:Op n)*K2=K2*(chir:Op n)):
    physicalPartnerRows Fplus*K2*(physicalPartnerRows Fminus)ᴴ=0:=by
  have hm:(chir:Op n)*(physicalPartnerRows Fminus)ᴴ= -(physicalPartnerRows Fminus)ᴴ:=by
    calc
      _=(physicalPartnerRows Fminus*(chir:Op n))ᴴ:=by rw [Matrix.conjTranspose_mul,hchir]
      _=(-physicalPartnerRows Fminus)ᴴ:=congrArg (fun X:Matrix (PIndex q) (Slot n) ℂ=>Xᴴ) hminus
      _=_:=by rw [Matrix.conjTranspose_neg]
  let A:=physicalPartnerRows Fplus*K2*(physicalPartnerRows Fminus)ᴴ
  have hA:A= -A:=by
    unfold A
    calc
      _=(physicalPartnerRows Fplus*(chir:Op n))*K2*(physicalPartnerRows Fminus)ᴴ:=by rw [hplus]
      _=physicalPartnerRows Fplus*((chir:Op n)*K2)*(physicalPartnerRows Fminus)ᴴ:=by simp only [Matrix.mul_assoc]
      _=physicalPartnerRows Fplus*(K2*(chir:Op n))*(physicalPartnerRows Fminus)ᴴ:=by rw [hcomm]
      _=physicalPartnerRows Fplus*K2*((chir:Op n)*(physicalPartnerRows Fminus)ᴴ):=by simp only [Matrix.mul_assoc]
      _= - (physicalPartnerRows Fplus*K2*(physicalPartnerRows Fminus)ᴴ):=by rw [hm,Matrix.mul_neg]
  have hz:A=0:=by
    ext i j
    have he:=congrArg (fun X:Matrix (PIndex p) (PIndex q) ℂ=>X i j) hA
    change A i j= -(A i j) at he
    have h2:(2:ℂ)*A i j=0:=by linear_combination he
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact hz

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPhysicalPartnerChirality
#print axioms ActualU08RosterHeightCap432.actualPhysicalChiralCrossZero
