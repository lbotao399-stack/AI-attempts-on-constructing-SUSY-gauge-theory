import ActualCorrectedCurrentCompactLeafPricesJan02
import ActualCProtectedOuterHeldJan02
import ActualOldC234RawGuardCallbacksJan02

/-! Exact compact bound on the actual existing profile/exponent
dispatch. These are finite witnesses, not small root rates.
The based-value compact identity is a genuine physical source
receipt until the imported original decoder is replayed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualChosenSeedSector851
open Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open scoped Matrix BigOperators

theorem actualCompactProfileExponentBoundJan02(pref value:ℂ)(p B:ℝ)
    (hp:0≤p∧p≤1)(hv:‖value‖≤B):
    ‖Complex.exp (-pref*(p:ℂ)*value)-1‖≤
      actualCurrentCompactMayerPriceJan02 (‖pref‖*B):=by
  have hn:0≤B:=(norm_nonneg _).trans hv
  apply actualCurrentCompactMayerBoundJan02
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg pref,hp.2]) hn)

theorem actualCompactHaarMayerBoundJan02(r p:ℝ)(hp:0≤p):
    ‖Complex.exp ((p:ℂ)*(Real.log (actualOldOwnerHaarSincRatio432 r):ℂ))-1‖≤1:=by
  have h:=actualOldOwnerHaarSincRatioBound432 r
  have hl:Real.log (actualOldOwnerHaarSincRatio432 r)≤0:=Real.log_nonpos h.1 h.2
  have hx:p*Real.log (actualOldOwnerHaarSincRatio432 r)≤0:=mul_nonpos_of_nonneg_of_nonpos hp hl
  rw [←Complex.ofReal_mul,Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have he:Real.exp (p*Real.log (actualOldOwnerHaarSincRatio432 r))≤1:=Real.exp_le_one_iff.mpr hx
  rw [abs_of_nonpos (sub_nonpos.mpr he)]
  linarith [Real.exp_nonneg (p*Real.log (actualOldOwnerHaarSincRatio432 r))]

theorem actualCompactDetMayerBoundJan02(d p:ℝ)(hp:0≤p∧p≤1):
    ‖Complex.exp (-(p:ℂ)*(d:ℂ))-1‖≤actualCurrentCompactMayerPriceJan02 |d|:=by
  simpa only [norm_one,one_mul,Complex.norm_real,Real.norm_eq_abs,neg_one_mul]
    using (actualCompactProfileExponentBoundJan02 1 (d:ℂ) p |d| hp (by rw [Complex.norm_real,Real.norm_eq_abs]))

theorem actualCompactSelectedScalarBoundJan02(short good:Bool)(hard outer:ℝ)
    (pref value:ℂ)(B:ℝ)(hh:0≤hard∧hard≤1)(ho:0≤outer∧outer≤1)(hv:‖value‖≤B):
    ‖Complex.exp (selectedScalarExponent short good hard outer pref value)-1‖≤
      actualCurrentCompactMayerPriceJan02 (‖pref‖*B):=by
  unfold selectedScalarExponent
  split
  · split
    · simp [actualCurrentCompactMayerPriceJan02];positivity
    · exact actualCompactProfileExponentBoundJan02 pref value outer B ho hv
  · split
    · exact actualCompactProfileExponentBoundJan02 pref value hard B hh hv
    · simp [actualCurrentCompactMayerPriceJan02];positivity

variable {N:ℕ+}
def actualCompactCUnitPriceJan02(R:ActualCScalarRecord N):ℝ:=
  match R with
  | .inl r=>actualCompactC2PriceJan02 r
  | .inr (.inl r)=>actualCompactC3PriceJan02 r
  | .inr (.inr r)=>actualCompactC4PriceJan02 r

theorem actualCompactCUnitBoundJan02(R:ActualCScalarRecord N)(U:Paper.GaugeField N)
    (h:∀x p c,‖actualStationaryBasedValue U x p c‖≤2):
    ‖actualCOuterUnitValue R U‖≤actualCompactCUnitPriceJan02 R:=by
  rcases R with r|r|r
  · exact actualCompactC2BoundJan02 r U (fun j c=>h _ _ c)
  · exact actualCompactC3BoundJan02 r U (fun j c=>h _ _ c)
  · exact actualCompactC4BoundJan02 r U (fun j c=>h _ _ c)

section OwnerProfile
variable {F B C K:Type}[DecidableEq F][DecidableEq B]
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOwnerProfileRealRangeJan02
    (X:XuGap.ActualPhysicalRowPriceBinding851.Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
    (Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)(active:Link n→Bool)
    (rlink:Link n→ℝ)(hχ:∀x,0≤χ x∧χ x≤1)(hρ:∀x,0≤rho x∧rho x≤1)
    (p:ActualOldOwnerProfileKey432 F B n):
    ∃u:ℝ,0≤u∧u≤1∧actualOldOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink p=(u:ℂ):=by
  have hs(a r:ℝ):0≤smallProfile χ a r∧smallProfile χ a r≤1:=hχ _
  have hl(a r:ℝ):0≤largeProfile χ a r∧largeProfile χ a r≤1:=by
    unfold largeProfile
    exact ⟨by linarith [(hs a r).2],by linarith [(hs a r).1]⟩
  rcases p with p|b|x|e|e
  · by_cases hp:p∈Sf
    · exact ⟨largeProfile χ (δ*X.t) (chord (X.fineGroup p)),(hl _ _).1,(hl _ _).2,by simp [actualOldOwnerProfileValue432,hp]⟩
    · exact ⟨smallProfile χ (δ*X.t) (chord (X.fineGroup p)),(hs _ _).1,(hs _ _).2,by simp [actualOldOwnerProfileValue432,hp]⟩
  · by_cases hb:b∈Sn
    · exact ⟨largeProfile χ (W*X.t) (chord (X.noiseGroup b)),(hl _ _).1,(hl _ _).2,by simp [actualOldOwnerProfileValue432,hb]⟩
    · exact ⟨smallProfile χ (W*X.t) (chord (X.noiseGroup b)),(hs _ _).1,(hs _ _).2,by simp [actualOldOwnerProfileValue432,hb]⟩
  · unfold actualOldOwnerProfileValue432
    split
    · exact ⟨1,by norm_num,by norm_num,by norm_num⟩
    · split
      · exact ⟨0,by norm_num,by norm_num,by norm_num⟩
      · exact ⟨1,by norm_num,by norm_num,by norm_num⟩
  · by_cases he:active e=true
    · exact ⟨smallProfile χ (cchart*X.t) (rlink e),(hs _ _).1,(hs _ _).2,by simp [actualOldOwnerProfileValue432,he]⟩
    · exact ⟨1,by norm_num,by norm_num,by simp [actualOldOwnerProfileValue432,he]⟩
  · by_cases he:active e=true
    · have hh:=actualOldOwnerHaarSincRatioBound432 (rlink e)
      refine ⟨rho (rlink e)*actualOldOwnerHaarSincRatio432 (rlink e),mul_nonneg (hρ _).1 hh.1,?_,?_⟩
      · exact (mul_le_mul (hρ _).2 hh.2 hh.1 (by norm_num)).trans_eq (by norm_num)
      · simp [actualOldOwnerProfileValue432,he]
    · exact ⟨1,by norm_num,by norm_num,by simp [actualOldOwnerProfileValue432,he]⟩
end OwnerProfile

section Profiles
variable {M:ℕ+}{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)

theorem actualCompactHardReadRangeJan02(χ:ℝ→ℝ)(cchart t:ℝ)
    (active:Link N.val→Bool)(rawHard:Finset (Link N.val))(z:A.used→ℝ)
    (hχ:∀x,0≤χ x∧χ x≤1):
    0≤actualCorrectedHardReadProfileJan02 A χ cchart t active rawHard z∧
    actualCorrectedHardReadProfileJan02 A χ cchart t active rawHard z≤1:=by
  unfold actualCorrectedHardReadProfileJan02 actualCorrectedHardLinkProfileJan02
  exact ⟨Finset.prod_nonneg (fun e _=>(hχ _).1),by
    calc
      _≤∏e∈rawHard.filter (fun e=>active e=true),(1:ℝ):=
        Finset.prod_le_prod (fun e _=>(hχ _).1) (fun e _=>(hχ _).2)
      _=1:=by simp⟩

theorem actualCompactShortProfileRangeJan02
    (V:Config M.val)(g:Site M.val→SU2)(χ:ℝ→ℝ)(R:ℝ)
    (active:Link N.val→Bool)(Cargs:List (Link M.val))(Fargs:List (Link N.val))
    (z:A.used→ℝ)(hχ:∀x,0≤χ x∧χ x≤1):
    0≤actualCorrectedShortProfileJan02 A V g χ R active Cargs Fargs z∧
    actualCorrectedShortProfileJan02 A V g χ R active Cargs Fargs z≤1:=by
  unfold actualCorrectedShortProfileJan02
  have hC:=actualListProfileProductRangeJan02
    (fun e=>smallProfile χ R (actualCorrectedAxialRadiusJan02 V g e)) Cargs (fun _=>hχ _)
  have hF:=actualListProfileProductRangeJan02
    (fun e=>smallProfile χ R (if active e then actualOldOneUsedLinkRadius432 A z e else 0)) Fargs (fun _=>hχ _)
  exact ⟨mul_nonneg hC.1 hF.1,(mul_le_mul hC.2 hF.2 hF.1 (by norm_num)).trans_eq (by norm_num)⟩
end Profiles

end Step17Source.Occupied.Marked
