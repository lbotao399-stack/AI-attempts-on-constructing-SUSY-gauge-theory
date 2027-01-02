import ActualOldReverseOwnerEnergyReentry432

/-! Literal proof-only unselected extension of the original
actual weighted current, with no new numerical slot or guard.
Source-only: original coimport pending. -/
namespace U07ActualNativeOwnerNumerics
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualAnnularOwnerReserve851
  XuGap.ActualAnnularAffineReserve851 XuGap.ActualNativeOwnerRawReserve851
  XuGap.ActualOwnerEnergyBinding851 XuGap.ActualOwnerNativeAnchorAffineBind851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualWeightedAnnularNative851
  XuGap.ActualSelectedEnergyRoster851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
variable (X:H→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (selF:H→F→Bool)(selB:H→B→Bool)(w:H→ℝ)
variable (cur:H→InputRow F B→ℝ)

def actualLiveAnnularFineAffineJan02 (h:H)(p:F)(i:Fin 2)(j:Fin 3):ℝ :=
  if selF h p then cur h (.inl (p,i,j))/Real.sqrt (w h)
  else trueFineResidual (X h) p i j

def actualLiveAnnularNoiseAffineJan02 (h:H)(b:B)(j:Fin 3):ℝ :=
  if selB h b then cur h (.inr (b,j))/Real.sqrt (w h)
  else trueNoiseResidual (X h) b j

theorem actualLiveAnnularCurrentSelectedJan02 (hw:∀h,0<w h)
    (h:H)(p:InputRow F B)
    (hp:physicalAffineSelected (selF h) (selB h) p=true):
    cur h p=weightedPhysicalAffine (w h)
      (actualLiveAnnularFineAffineJan02 X selF w cur h)
      (actualLiveAnnularNoiseAffineJan02 X selB w cur h) p:=by
  have h0:Real.sqrt (w h)≠0:=ne_of_gt (Real.sqrt_pos.2 (hw h))
  cases p with
  | inl q =>
    rcases q with ⟨p,i,j⟩
    simp only [physicalAffineSelected,Sum.elim_inl] at hp
    simp only [weightedPhysicalAffine,Sum.elim_inl,actualLiveAnnularFineAffineJan02,hp,if_true]
    field_simp
  | inr q =>
    rcases q with ⟨b,j⟩
    simp only [physicalAffineSelected,Sum.elim_inr] at hp
    simp only [weightedPhysicalAffine,Sum.elim_inr,actualLiveAnnularNoiseAffineJan02,hp,if_true]
    field_simp

private theorem selected_affine_bounds (s v u A E:ℝ)(hs:0<s)
    (hA:|v|≤s*A)(hE:|s*u-v|≤s*E):
    |v/s|≤A ∧ |u-v/s|≤E:=by
  have he:u-v/s=(s*u-v)/s:=by field_simp <;> ring
  constructor
  · rw [abs_div,abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr (by simpa [mul_comm] using hA)
  · rw [he,abs_div,abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr (by simpa [mul_comm] using hE)

/-- The actual fine annular proof-only extension inherits the
true residual bound offselected, and on selected rows the
same-weighted physical current and difference bounds. -/
theorem actualLiveAnnularFineBoundsJan02 (hw:∀h,0<w h)
    (h:H)(p:F)(i:Fin 2)(j:Fin 3)(A E:ℝ)(hE0:0≤E)
    (hT:|trueFineResidual (X h) p i j|≤A)
    (hC:selF h p=true→|cur h (.inl (p,i,j))|≤Real.sqrt (w h)*A)
    (hD:selF h p=true→
      |Real.sqrt (w h)*trueFineResidual (X h) p i j-cur h (.inl (p,i,j))|≤Real.sqrt (w h)*E):
    |actualLiveAnnularFineAffineJan02 X selF w cur h p i j|≤A ∧
    |trueFineResidual (X h) p i j-actualLiveAnnularFineAffineJan02 X selF w cur h p i j|≤E:=by
  cases hp:selF h p with
  | false => simp [actualLiveAnnularFineAffineJan02,hp,hT,hE0]
  | true =>
    simpa [actualLiveAnnularFineAffineJan02,hp] using
      selected_affine_bounds _ _ _ A E (Real.sqrt_pos.2 (hw h)) (hC hp) (hD hp)

theorem actualLiveAnnularNoiseBoundsJan02 (hw:∀h,0<w h)
    (h:H)(b:B)(j:Fin 3)(A E:ℝ)(hE0:0≤E)
    (hT:|trueNoiseResidual (X h) b j|≤A)
    (hC:selB h b=true→|cur h (.inr (b,j))|≤Real.sqrt (w h)*A)
    (hD:selB h b=true→
      |Real.sqrt (w h)*trueNoiseResidual (X h) b j-cur h (.inr (b,j))|≤Real.sqrt (w h)*E):
    |actualLiveAnnularNoiseAffineJan02 X selB w cur h b j|≤A ∧
    |trueNoiseResidual (X h) b j-actualLiveAnnularNoiseAffineJan02 X selB w cur h b j|≤E:=by
  cases hb:selB h b with
  | false => simp [actualLiveAnnularNoiseAffineJan02,hb,hT,hE0]
  | true =>
    simpa [actualLiveAnnularNoiseAffineJan02,hb] using
      selected_affine_bounds _ _ _ A E (Real.sqrt_pos.2 (hw h)) (hC hb) (hD hb)

end
end U07ActualNativeOwnerNumerics
