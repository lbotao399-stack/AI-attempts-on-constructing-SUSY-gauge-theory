import ExactContacts.Chirality
import SectorGap.BlockPrices

/-!
# Ordinary coefficients constructed from an ordered map

The conjugation on the coefficient space is exact. Cleaning the empty
word is forced by rawDim. We keep its coefficient separately.
-/

noncomputable section
open LatticeGap LatticeCharacter SectorGap.LocalOrder
namespace ExactContacts
open SectorGap.LocalOrder.Wick (scaleBy clean constant correct convertAt transform)

theorem quarter_scale (a s : ℝ) (P : Raw) :
    rawQuarter (scaleBy a s P) = scaleBy a s (rawQuarter P) := by
  suffices e : rawQuarter.comp (scaleBy a s) = (scaleBy a s).comp rawQuarter from
    DFunLike.congr_fun e P
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Function.comp_apply,AlgHom.comp_apply,Wick.scaleBy_letter,rawQuarter_gen,map_smul]
  exact smul_comm ..

theorem quarter_clean (P : Raw) : rawQuarter (clean P) = clean (rawQuarter P) := by
  have h : constant.comp rawQuarter = constant := by
    apply FreeAlgebra.hom_ext
    funext p
    simp [constant,rawQuarter_gen]
  have e : constant (rawQuarter P) = constant P := DFunLike.congr_fun h P
  rw [Wick.clean_apply,Wick.clean_apply,map_sub,map_smul,map_one,e]

/-- The polynomial part, in physical units, with no constant. -/
def plainAt (a : ℝ) : Raw →ₗ[ℂ] Raw :=
  (scaleBy a 1).toLinearMap ∘ₗ clean ∘ₗ wick fermion Wick.pairing ∘ₗ (scaleBy a (-1)).toLinearMap

/-- The same word's numerical coefficient of the unit. -/
def unitAt (a : ℝ) : Raw →ₗ[ℂ] ℂ :=
  constant.toLinearMap ∘ₗ wick fermion Wick.pairing ∘ₗ (scaleBy a (-1)).toLinearMap

theorem plain_apply (a : ℝ) (P : Raw) :
    plainAt a P = scaleBy a 1 (clean (wick fermion Wick.pairing (scaleBy a (-1) P))) := rfl

theorem unit_apply (a : ℝ) (P : Raw) :
    unitAt a P = constant (wick fermion Wick.pairing (scaleBy a (-1) P)) := rfl

theorem plain_quarter (a : ℝ) (P : Raw) :
    plainAt a P = rawQuarter (convertAt a (rawQuarter (rawQuarter (rawQuarter P)))) := by
  simp only [plain_apply,Wick.convert_apply,quarter_scale,quarter_clean,chiral_inverse]

variable {tr : Trajectory}

def ordinary (R : Renormalization tr) : Renormalization tr :=
  rotate (transform (rotate (rotate (rotate R))))

theorem ordinary_row (R : Renormalization tr) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (ordinary R).ren i N V γ = plainAt (tr.a N) (R.ren i N V γ) :=
  (plain_quarter _ _).symm

theorem plain_dim {a : ℝ} (ha : 0 < a) {P : Raw} {k : ℕ} (h : P ∈ polyDim k) :
    plainAt a P ∈ polyDim k := by
  rw [plain_quarter]
  exact rawQuarter_dim (Wick.convert_dim ha (rawQuarter_dim (rawQuarter_dim (rawQuarter_dim h))))

theorem plain_turn (a : ℝ) (u : XuGap.ActualFiniteSU2OverlapU01.SU2) (P : Raw) :
    plainAt a (turn u P) = turn u (plainAt a P) := by
  simp only [plain_quarter,← turn_quarter,Wick.convert_turn]

theorem clean_raw {P : Raw} {k : ℕ} (h : P ∈ rawDim k) : clean P = P := by
  unfold rawDim at h
  induction h using Submodule.span_induction with
  | mem Q e =>
    obtain ⟨l,m,_,rfl⟩ := e
    cases l with
    | nil => contradiction
    | cons p l => exact Wick.clean_cons p l
  | zero => exact map_zero _
  | add P Q _ _ hp hq => rw [map_add,hp,hq]
  | smul c P _ hp => rw [map_smul,hp]

theorem clean_after {T : Raw →ₗ[ℂ] Raw} (h : T 1 = 1) (P : Raw) :
    clean (T (clean P)) = clean (T P) := by
  rw [Wick.clean_apply P,map_sub,map_smul,h,map_sub,map_smul,Wick.clean_nil,smul_zero,sub_zero]

theorem plain_convert {a : ℝ} (ha : 0 < a) {P : Raw} {k : ℕ} (h : P ∈ rawDim k) :
    plainAt a (convertAt a P) = P := by
  rw [plain_apply,Wick.convert_apply,Wick.scaleBy_inv ha,clean_after (wick_one _ _),
      wick_correct,clean_raw (Wick.scale_raw ha _ h)]
  simpa only [neg_neg] using Wick.scaleBy_inv ha (-1) P

theorem convert_plain {a : ℝ} (ha : 0 < a) {P : Raw} {k : ℕ} (h : P ∈ rawDim k) :
    convertAt a (plainAt a P) = P := by
  have one : correct 1 = 1 := by rw [correct_eq,wick_one]
  rw [Wick.convert_apply,plain_apply,Wick.scaleBy_inv ha,clean_after one,
      correct_wick,clean_raw (Wick.scale_raw ha _ h)]
  simpa only [neg_neg] using Wick.scaleBy_inv ha (-1) P

end ExactContacts
