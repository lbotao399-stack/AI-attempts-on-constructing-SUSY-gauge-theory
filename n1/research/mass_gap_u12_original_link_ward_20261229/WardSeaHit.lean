import XuGap.WardSeaFrame

/-!
# Original massive and massless hits in physical units

Keep both the smeared test and the shifted row. The same coefficient
is used for each surviving list. In particular the contact is weighted
by the physical cell volume a^4.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β : ℝ} (ha : gaugeDensity β U ≠ 0)
    (m : ℝ) {I : Type} (f r : I → Test (Slot n)) (b : I → I → ℂ)
    (g : Test (Slot n))

def physicalHit (i : I) : ℂ :=
  (g ᵥ* (massive U m * -charge)) ⬝ᵥ f i + (g ᵥ* -charge) ⬝ᵥ r i

def scaledDirection (a : ℝ) := ((a*Real.sqrt a : ℝ):ℂ) • g

theorem scaled_equation (a : ℝ) :
    scaledDirection g a ᵥ* massive U m = equationRow a m U g := by
  rw [scaledDirection,Matrix.vecMul_smul]
  rfl

theorem scaled_hit (a : ℝ) (h : 0 ≤ a) (i : I) :
    (fieldFrame n).hit (smearedGluinoRow a ∘ f) (smearedGluinoRow a ∘ r)
      (scaledDirection g a) (equationRow a m U g) i =
        (a:ℂ)^4 * physicalHit U m f r g i := by
  have p (u : Test (Slot n)) :
      smearedGluinoRow a u = ((a^2*Real.sqrt a:ℝ):ℂ) • u := rfl
  rw [← scaled_equation]
  change chargePair charge (scaledDirection g a ᵥ* massive U m) (smearedGluinoRow a (f i)) +
    chargePair charge (scaledDirection g a) (smearedGluinoRow a (r i)) = _
  rw [hit_row _ charge_transpose,scaledDirection,p,p,Matrix.vecMul_smul,
    Matrix.vecMul_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul]
  have e : a*Real.sqrt a * (a^2*Real.sqrt a) = a^4 := by
    calc
      _ = a^3 * (Real.sqrt a)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt h]; ring
  simp only [smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,e,Complex.ofReal_pow,
    physicalHit,mul_add]

include ha

theorem sea_ward (l : List I) (x : Bra (Slot n)) :
    fieldKet U m ((fieldFrame n).observe f r b
      ((fieldFrame n).equation g (g ᵥ* massive U m) x) l) =
      mark (physicalHit U m f r g)
        (fun k => fieldKet U m ((fieldFrame n).observe f r b x k)) l := by
  have e : (fieldFrame n).hit f r g (g ᵥ* massive U m) = physicalHit U m f r g :=
    funext fun i => hit_row _ charge_transpose g (f i) (r i)
  rw [Frame.observe_ward _ _ _ _ _ _ _ (sea_equation U ha m g),e]

#print axioms XuGap.Measured.Sea.physicalHit
#print axioms XuGap.Measured.Sea.scaledDirection
#print axioms XuGap.Measured.Sea.scaled_equation
#print axioms XuGap.Measured.Sea.scaled_hit
#print axioms XuGap.Measured.Sea.sea_ward

end XuGap.Measured.Sea
