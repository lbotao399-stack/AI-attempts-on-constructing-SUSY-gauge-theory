import ActualCorrectedCurrentNonratioJan02

/-! Actual physical argument roster for the original default
rare telescope and its exact plateau identities. The hardRaw
list is the literal numeric/raw-test source already registered.
No arbitrary outside repair read, no Gaussian resampling. Native
source-only, physical strict plateau proof given in companion note. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualChosenSeedSector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {F B C K : Type}
  [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq B] [DecidableEq C]
local notation "Pr" => ActualOldOwnerProfileKey432 F B n

/-- For fine/noise/q use all actual active positive raw
arguments incl negative tests. Broad uses exactly its one
active regular physical link. Haar is NOT a default. -/
def actualCorrectedDefaultRareArgsJan02
    (active : Link n → Bool) (hardRaw : Pr → Finset (Link n))
    (p : Pr) : Finset (Link n) :=
  match p with
  | .inr (.inr (.inr (.inl e))) => if active e then {e} else ∅
  | .inr (.inr (.inr (.inr _))) => ∅
  | q => (hardRaw q).filter (fun e => active e = true)

/-- The actual original chi is one on [0,1] and zero on
[4,infinity). Choose scale so nonzero entails actual standardized
radius <= guard*S. Original rare prefix order is separately fixed. -/
def actualCorrectedDefaultRareProfileJan02
    (χ : ℝ → ℝ) (guard S : ℝ) (_ : Link n) (radius : ℝ) : ℝ :=
  smallProfile χ (guard * S / 2) radius

theorem actualCorrectedSmallProfileOneJan02
    (χ : ℝ → ℝ) (a radius : ℝ)
    (ha : 0<a) (hr : 0≤radius) (hs : radius≤a)
    (hχ : ∀ x,0≤x → x≤1 → χ x=1) :
    smallProfile χ a radius = 1 := by
  unfold smallProfile
  have hn : 0 ≤ radius/a := div_nonneg hr ha.le
  have hle : radius/a ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using hs)
  exact hχ _ (sq_nonneg _) (by nlinarith)

theorem actualCorrectedDefaultRareProfileSupportJan02
    (χ : ℝ → ℝ) (guard S : ℝ) (e : Link n) (radius : ℝ)
    (hg : 0<guard) (hS : 0<S)
    (hχ : ∀ x,4≤x → χ x=0)
    (h : actualCorrectedDefaultRareProfileJan02 χ guard S e radius ≠ 0) :
    radius ≤ guard*S := by
  have ha : 0 < guard*S/2 := div_pos (mul_pos hg hS) (by norm_num)
  have hh := actualSmallProfileUpper χ (guard*S/2) radius ha hχ h
  linarith

end Step17Source.Occupied.Marked
