import B7ActualOldNativeMod4Trace432
import B7ActualOldOriginalChiralIndexConditional432

/-! The actual old ordinary all-AP massless contact vanishes pointwise
under the original admission and the explicit stronger fine-index
collar and period. The true fine raw parity replica is the witness for
the native mod-four theorem. No claim about the full old Haar law or
its distinct magnetic periodic sector. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Index.Section Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open B7ActualOldNativeDoubledNode B7ActualOldAuthorPhysicalGroup
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open LatticeGap Recon.Flux

theorem oldNativeFineIndexMod4Contact432 (m B:Side)(e β a:ℝ)(b:Ample B e)
    (U:Config (CSide m B).val)(x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val)
    (hadm:gaugeDensity β U≠0)
    (h:∀v:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val,∀i j:Fin 4,i≠j→
      ‖YM.CF.SU.fund (groupEquiv (groupFace U v i j))-1‖≤e ∧
      ‖(matter (groupEquiv (groupFace U v i j))).val-1‖≤e):
    berezin U 0 (oldPlusContact a x)=0:=
  actual_A_old_trace_mod4_contact_zero (oldNativeIndexGeometry m B) β a U x hadm
    (oldNativeFineIndexMod4Trace432 m B e β b U h)

private theorem oldNativeIsometryNorm432 {r k:Type*}[Fintype r][DecidableEq r][Fintype k][DecidableEq k]
    (J:Matrix r k ℂ)(h:Jᴴ*J=1):‖J‖≤1:=by
  have q:=Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [h] at q
  have h1:‖(1:Matrix k k ℂ)‖≤1:=by
    letI:CStarAlgebra (Matrix k k ℂ):={}
    exact IsStarProjection.norm_le _ (.one _)
  nlinarith [norm_nonneg J]

private theorem oldNativePartNear432 {r k:Type*}[Fintype r][DecidableEq r][Fintype k][DecidableEq k]
    (A:Matrix r r ℂ)(B:Matrix k k ℂ)(J:Matrix r k ℂ)(h:Jᴴ*J=1)(he:A*J=J*B):‖B-1‖≤‖A-1‖:=by
  have hf:B-1=Jᴴ*(A-1)*J:=by
    rw [Matrix.mul_assoc,Matrix.sub_mul,he,Matrix.one_mul,Matrix.mul_sub,←Matrix.mul_assoc,h,Matrix.one_mul]
  have ha:=oldNativeIsometryNorm432 J h
  have hb:‖Jᴴ‖≤1:=by rw [Matrix.l2_opNorm_conjTranspose];exact ha
  rw [hf]
  calc
    _≤‖Jᴴ*(A-1)‖*‖J‖:=Matrix.l2_opNorm_mul _ _
    _≤‖Jᴴ*(A-1)‖:=mul_le_of_le_one_right (norm_nonneg _) ha
    _≤‖Jᴴ‖*‖A-1‖:=Matrix.l2_opNorm_mul _ _
    _≤‖A-1‖:=mul_le_of_le_one_left (norm_nonneg _) hb

theorem oldNativeMatterNear432 (u:YM.CF.SU.E):‖(matter u).val-1‖≤2*‖YM.CF.SU.fund u-1‖:=
  (oldNativePartNear432 _ _ _ ad_iso (ad_turn u)).trans (roll_near u)

theorem oldNativeFineIndexMod4ContactFund432 (m B:Side)(e β a:ℝ)(b:Ample B e)
    (U:Config (CSide m B).val)(x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val)
    (hadm:gaugeDensity β U≠0)
    (h:∀v:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val,∀i j:Fin 4,i≠j→
      ‖plaquette U v i j-(1:Mat2)‖≤e/2):
    berezin U 0 (oldPlusContact a x)=0:=by
  apply oldNativeFineIndexMod4Contact432 m B e β a b U x hadm
  intro v i j hij
  have hf:‖YM.CF.SU.fund (groupEquiv (groupFace U v i j))-1‖≤e/2:=by
    change ‖XuGap.ActualFiniteSU2OverlapU01.fundamental (groupFace U v i j)-1‖≤e/2
    rw [groupFace_fundamental]
    exact h v i j hij
  refine ⟨hf.trans (by linarith [b.1]),?_⟩
  exact (oldNativeMatterNear432 _).trans (by linarith)

theorem oldNativeFineIndexMod4ContactExists432:
    ∃B₀:ℕ,∀B:Side,B₀≤B.val→∃ε:ℝ,0<ε ∧
      ∀(m:Side)(β a:ℝ)(U:Config (CSide m B).val)(x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val),
        gaugeDensity β U≠0→
        (∀v:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val,∀i j:Fin 4,i≠j→
          ‖plaquette U v i j-(1:Mat2)‖≤ε)→berezin U 0 (oldPlusContact a x)=0:=by
  obtain ⟨B₀,hB⟩:=ample_exists
  refine ⟨B₀,fun B h=>?_⟩
  obtain ⟨e,he,hAmp⟩:=hB B h
  refine ⟨e/2,half_pos he,?_⟩
  intro m β a U x hadm hcut
  exact oldNativeFineIndexMod4ContactFund432 m B e β a (hAmp e he.le le_rfl) U x hadm hcut
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldNativeFineIndexMod4Contact432

#print axioms B7ActualOldOriginalObsGauge.oldNativeFineIndexMod4ContactFund432

#print axioms B7ActualOldOriginalObsGauge.oldNativeFineIndexMod4ContactExists432
