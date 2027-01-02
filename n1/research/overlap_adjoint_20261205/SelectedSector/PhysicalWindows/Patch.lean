import PhysicalWindows.Curved
import PhysicalWindows.Count

/-! Insert the actual entry comparisons in the flat reconstruction. Every patch may choose its own local color frame and trees. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open Matrix
variable {x : Coordinate n} {Z : Link n → Matrix (Fin 3) (Fin 3) ℝ}
variable [Fintype F] {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {a : F → Coordinate n} {R : ℕ} {A D t : ℝ} {w : F → ℝ}

def Patch (W : Windows I (Coordinate n)) (V : Rows (Coordinate n) F)
    (a : F → Coordinate n) (B Kf Kc Kt R : ℕ) (A D t : ℝ) (x : Coordinate n) : Prop :=
  ∃ (Z : Link n → Matrix (Fin 3) (Fin 3) ℝ) (P : Finset (CurlRead n)) (Q : Cochain n → ℝ),
    (Z x.1)ᵀ * Z x.1 = 1 ∧ Stencil W.active B Kf Kc Kt x.1 P Q ∧
    Compare W V a R Z x A D t Q ∧
    ∀ p ∈ P, Compare W V a R Z x A D t (face p)

def cost (B Kf Kc Kt : ℕ) : ℝ :=
  2 + 2 * (expense B Kf Kc Kt)^2 * (faceCount B : ℝ)

theorem Patch.bound (hn : 1 < n) (hc : colors W.active) (hx : x ∈ W.active)
    (h : Patch W V a B Kf Kc Kt R A D t x) (u : Coordinate n → ℝ) :
    (u x)^2 ≤ cost B Kf Kc Kt * rowCost W V a R x A D t u := by
  obtain ⟨Z,P,Q,hZ,g,q,p⟩ := h
  let U := slice W.active (turn Z x.1 u) x.2
  let L := rowCost W V a R x A D t u
  have idc : U x.1 = u x := by
    rw [show U x.1 = turn Z x.1 u x from if_pos hx]
    exact based Z hZ u x.2
  have f : curlEnergy U P ≤ (faceCount B:ℝ)*L := by
    unfold curlEnergy
    refine (Finset.sum_le_card_nsmul P _ L (fun i hi =>
      (p i hi).bound hc (face_entries i) u)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast g.faces) (rowCost_nn u)
  have b : (Q U)^2 ≤ L := q.bound hc g.entries u
  rw [← idc]
  refine (g.square hn (turn Z x.1 u) x.2).trans ?_
  unfold cost
  rw [add_mul,mul_assoc (2 * _ ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
    (mul_le_mul_of_nonneg_left f (by positivity))

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.Patch
#print axioms XuGap.PhysicalWindows.cost
#print axioms XuGap.PhysicalWindows.Patch.bound
