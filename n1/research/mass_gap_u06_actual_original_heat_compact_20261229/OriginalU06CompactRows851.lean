import XuGap.OriginalU06HeatRestore851
import XuGap.ActualRapidBandMapOfBlocks
import XuGap.ActualRapidSeminorm

/-! Original compact time integration gives arbitrary transfer
decay, rather than a selected power-growth column. This constructs
the smooth-core field from actual compact block operators. -/
noncomputable section
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (S:JointSpectrum H)
 (D:ℕ→ℕ→H→L[ℂ]H) (N:ℕ)
 (hL:∀ j k,S.resolution.band j*D j k=D j k)
 (hR:∀ j k,D j k*S.resolution.band k=D j k)

def OriginalU06ActualTransfer851:Prop :=
  ∀ r:ℕ,∃ C:ℝ,0≤C∧∀ j k:ℕ,‖D j k‖≤
    C*(1+(j:ℝ)+k)^N/(1+|(j:ℝ)-(k:ℝ)|)^r

variable (hD:OriginalU06ActualTransfer851 D N)

include hD in
omit [CompleteSpace H] in
theorem originalU06Transfer_rows851:
    ∀ p:ℕ,∃ C:ℝ,∃ m:ℕ,0≤C∧∀ j k:ℕ,(1+(j:ℝ))^p*‖D j k‖≤C*(1+(k:ℝ))^m:=by
  intro p
  obtain ⟨C,hC,hb⟩:=hD (p+N)
  refine ⟨C*2^N,p+N,by positivity,fun j k=>?_⟩
  let a:ℝ:=1+(k:ℝ)
  let b:ℝ:=1+|(j:ℝ)-(k:ℝ)|
  have ha:0<a:=by unfold a;positivity
  have hb':0<b:=by unfold b;positivity
  have hJ:1+(j:ℝ)≤a*b:=by
    unfold a b
    have h1:(j:ℝ)-(k:ℝ)≤|(j:ℝ)-(k:ℝ)|:=le_abs_self _
    nlinarith [Nat.cast_nonneg (α:=ℝ) k,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-(k:ℝ)))]
  have hJK:1+(j:ℝ)+k≤2*a*b:=by
    unfold a b at *
    have h1:(j:ℝ)-(k:ℝ)≤|(j:ℝ)-(k:ℝ)|:=le_abs_self _
    nlinarith [abs_nonneg ((j:ℝ)-(k:ℝ)),Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-(k:ℝ)))]
  have hDn:(1+(j:ℝ))^p*‖D j k‖≤(1+(j:ℝ))^p*(C*(1+(j:ℝ)+k)^N/b^(p+N)):=
    mul_le_mul_of_nonneg_left (hb j k) (by positivity)
  refine hDn.trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hPowJ:=pow_le_pow_left₀ (by positivity) hJ p
  have hPowJK:=pow_le_pow_left₀ (by positivity) hJK N
  calc
    _≤(a*b)^p*(C*(2*a*b)^N):=
      mul_le_mul hPowJ (mul_le_mul_of_nonneg_left hPowJK hC) (by positivity) (by positivity)
    _=C*2^N*(1+(k:ℝ))^(p+N)*b^(p+N):=by
      rw [pow_add,pow_add,mul_pow,mul_pow,mul_pow]
      unfold a
      ring

def originalU06CompactMap851:ActualRapidBandMap S.resolution :=
  actualRapidBandMapOfBlocks S.resolution D hL (originalU06Transfer_rows851 D N hD)

def originalU06CompactCore851:Module.End ℂ S.resolution.smooth :=
  (originalU06CompactMap851 S D N hL hD).linear S.resolution

theorem originalU06Compact_regular851:
    ActualSeminormRegular S (originalU06CompactCore851 S D N hL hD):=
  actualRapidBandMap_semiregular S _

include hR in
theorem originalU06Compact_block851 (j k:ℕ) (v:H):
    S.resolution.band j
      (originalU06CompactCore851 S D N hL hD ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:H)=D j k v:=by
  change S.resolution.band j ((originalU06CompactMap851 S D N hL hD).value S.resolution
    ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩)=_
  rw [ActualRapidBandMap.value_on_band]
  change S.resolution.band j (actualBlockColumn D k (S.resolution.band k v))=_
  rw [actualBlockColumn_slice S.resolution D hL (originalU06Transfer_rows851 D N hD)]
  have h:=congrArg (fun A:H→L[ℂ]H=>A v) (hR j k)
  exact h

#print axioms XuGap.NativeSchwartz.originalU06Transfer_rows851
#print axioms XuGap.NativeSchwartz.originalU06Compact_regular851
#print axioms XuGap.NativeSchwartz.originalU06Compact_block851
end XuGap.NativeSchwartz
