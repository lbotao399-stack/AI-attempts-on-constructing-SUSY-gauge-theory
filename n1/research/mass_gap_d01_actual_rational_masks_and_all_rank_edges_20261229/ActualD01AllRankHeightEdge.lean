import XuGap.ActualD01SpectralProjection
import XuGap.CenteredEquation
namespace XuGap.ActualD01AllRankHeightEdge
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection
open XuGap.OriginalMeasure.Occupied
variable {n:ℕ} [NeZero n]
/-- A positive-height right preimage uses D† on the actual original spectral subspace,
not an inverse of D on the global configuration. -/
def heightPreimage (U:Config n) (c:ℝ) (h:Test (Slot n)):Test (Slot n):=
  h ᵥ* (((c^2:ℝ):ℂ)⁻¹ • (heightProjection U c*star (overlap U)))
theorem height_preimage_right (U:Config n) (c:ℝ) (hc:0<c) (h:Test (Slot n)):
    heightPreimage U c h ᵥ* overlap U=h ᵥ* heightProjection U c := by
  have hE:Commute (heightProjection U c) (inverseEnergy U):=
    energyMask_commutes U _ _ (Commute.refl _)
  have hc':((c^2:ℝ):ℂ)≠0:=by exact_mod_cast (sq_pos_of_pos hc).ne'
  unfold heightPreimage
  rw [Matrix.vecMul_vecMul,smul_mul_assoc,mul_assoc]
  change h ᵥ* (((c^2:ℝ):ℂ)⁻¹ • (heightProjection U c*inverseEnergy U))=_
  rw [hE.eq,height_energy,smul_smul,inv_mul_cancel₀ hc',one_smul]
/-- Exact centered removal row for the positive spectral height. -/
def heightRemoval (U:Config n) (c:ℝ) (h:Test (Slot n)):Test (Slot n):=
  heightPreimage U c h ᵥ* ((1-overlap U)*charge)
/-- On the regular stratum the same deletion row is the literal centered inverse
on the positive height; the definition above remains meaningful at deficient rank. -/
theorem regular_height_removal (U:Config n) (hu:IsUnit (overlap U))
    (c:ℝ) (hc:0<c) (h:Test (Slot n)):
    heightRemoval U c h=(h ᵥ*heightProjection U c) ᵥ* (centeredInverse U*charge) := by
  obtain ⟨hl,hr⟩:=inverse_two_sided (overlap U) hu
  have hpre:heightPreimage U c h=(h ᵥ*heightProjection U c) ᵥ* (overlap U)⁻¹:=by
    rw [←height_preimage_right U c hc h,Matrix.vecMul_vecMul,hr,Matrix.vecMul_one]
  rw [heightRemoval,hpre,Matrix.vecMul_vecMul,←mul_assoc,mul_sub,mul_one,hl,centeredInverse]
/-- Valid for every admitted original gauge field and arbitrary bra, including deficient rank.
This is the high-endpoint Ward/removal identity, not a Pfaffian division. -/
theorem original_centered_height_remove (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (c:ℝ) (hc:0<c) (h:Test (Slot n)) (a:Bra (Slot n)):
    original U (centered charge (h ᵥ*heightProjection U c) a)=
      -original U (remove (heightRemoval U c h) a) := by
  have he:=annihilator ha (heightPreimage U c h) a
  rw [height_preimage_right U c hc h] at he
  exact he
/-- One exact contraction step on the preceding centered row, valid for every remainder bra.
Iterating this step over an ordered word retains the kernel saturation automatically. -/
theorem original_centered_height_edge (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (c:ℝ) (hc:0<c) (h l:Test (Slot n)) (a:Bra (Slot n)):
    original U (centered charge (h ᵥ*heightProjection U c) (centered charge l a))=
      -(heightRemoval U c h ⬝ᵥ l)*original U a+
        original U (centered charge l (remove (heightRemoval U c h) a)) := by
  rw [original_centered_height_remove β U ha c hc h,remove_centered,map_sub,map_smul,smul_eq_mul]
  ring
/-- Ordered centered word on a list, outermost row first. -/
def centeredList : List (Test (Slot n)) → Bra (Slot n)
  | [] => 1
  | u::us => centered charge u (centeredList us)
/-- Explicit alternating deletion at every slot. At each recursion the unchosen
head is put back with the minus sign, so the i-th deletion has sign (−1)^i. -/
def edgeDeletedList (z:Test (Slot n)) : List (Test (Slot n)) → Bra (Slot n)
  | [] => 0
  | u::us => (z ⬝ᵥ u) • centeredList us - centered charge u (edgeDeletedList z us)
omit [NeZero n] in
theorem remove_centered_list (z:Test (Slot n)) (xs:List (Test (Slot n))):
    remove z (centeredList xs)=edgeDeletedList z xs := by
  induction xs with
  | nil => exact remove_empty z
  | cons u us ih =>
    rw [centeredList,edgeDeletedList,remove_centered,ih]
/-- Full all-rank positive-height extraction on the original centered ordered characteristic.
This is the finite deletion expansion; weights and history estimates are separate. -/
theorem original_height_word_deletion (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (c:ℝ) (hc:0<c) (h:Test (Slot n)) (xs:List (Test (Slot n))):
    original U (centered charge (h ᵥ*heightProjection U c) (centeredList xs))=
      -original U (edgeDeletedList (heightRemoval U c h) xs) := by
  rw [original_centered_height_remove β U ha c hc h,remove_centered_list]
#print axioms remove_centered_list
#print axioms original_height_word_deletion
#print axioms height_preimage_right
#print axioms regular_height_removal
#print axioms original_centered_height_remove
#print axioms original_centered_height_edge
end
end XuGap.ActualD01AllRankHeightEdge
