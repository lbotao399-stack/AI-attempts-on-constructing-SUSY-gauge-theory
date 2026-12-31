import ChargeLimit.BilinearVector
import ChargeLimit.ScaleTest
import ChargeLimit.UnitTile

/-! The one-point contribution at short distance. Translation
invariance makes this contribution proportional to the ordinary
four-dimensional volume, independently in each sector. -/
noncomputable section
open Paper MeasureTheory
open scoped InnerProductSpace
namespace ChargeLimit.Ordered
open Physical Cells

variable {T : QuantumTheory} (W : IsWightman T) (l : Paper.Field)

def onePoint : Test →L[ℂ] ℂ :=
  (innerSL ℂ T.vacuum).comp (fieldCLM (kin W) W.tempered l (vacuum (kin W)))

lemma onePoint_word (f : Test) : onePoint W l f = vacuumNumber (kin W) [(l,f)] := rfl

lemma onePoint_shift (a : X) (f : Test) : onePoint W l (shiftBy a f) = onePoint W l f := by
  have he := shift_field (kin W) a l f (vacuum (kin W))
  rw [fixed] at he
  have h := (T.poincare a 1).inner_map_map T.vacuum (T.field l f (vacuum (kin W)))
  rw [W.vacuum_invariant,← act_val (kin W),he] at h
  exact h

lemma onePoint_compact {f : Test} (hf : HasCompactSupport (⇑f)) :
    onePoint W l f = (∫ x, f x) * onePoint W l (tile standard) := by
  obtain ⟨i,hi⟩ := supported.exists hf
  obtain ⟨j,hj⟩ := supported.exists (tile_compact standard)
  have hh := balance (onePoint W l) (f:=f) (g:=tile standard)
    (supported.mono hi (le_max_left i j)) (supported.mono hj (le_max_right i j))
    (fun a _ => onePoint_shift W l a _) (fun a _ => onePoint_shift W l a _)
  rwa [tile_integral,one_mul] at hh

lemma onePoint_eq (f : Test) :
    onePoint W l f = (∫ x, f x) * onePoint W l (tile standard) := by
  let J : Test →L[ℂ] ℂ := SchwartzMap.integralCLM ℂ volume
  have h (n : ℕ) : onePoint W l (cut n f) = J (cut n f) * onePoint W l (tile standard) :=
    onePoint_compact W l ((isCompact_closedBall (0:X) _).of_isClosed_subset
      (isClosed_tsupport _) (cut_support n f))
  refine tendsto_nhds_unique ((onePoint W l).continuous.continuousAt.tendsto.comp
    (cut_tendsto f)) ?_
  exact (((J.continuous.continuousAt.tendsto.comp (cut_tendsto f)).mul_const
    (onePoint W l (tile standard))).congr fun n => (h n).symm)

lemma scale_integral (f : Test) {s : ℝ} (hs : 0 < s) :
    (∫ x, dilate s f x) = (s:ℂ)^4 * ∫ x, f x := by
  have he : Module.finrank ℝ X = 4 := by simp [X]
  simp only [dilate_apply hs]
  rw [Measure.integral_comp_inv_smul_of_nonneg _ f hs.le,he,Complex.real_smul,Complex.ofReal_pow]

lemma onePoint_dilate {f : Test} {s : ℝ} (hs : 0 < s) :
    vacuumNumber (kin W) [(l,dilate s f)] = (s:ℂ)^4 * vacuumNumber (kin W) [(l,f)] := by
  rw [← onePoint_word W,← onePoint_word W,onePoint_eq W l (dilate s f),onePoint_eq W l f,
    scale_integral f hs,mul_assoc]

def pairWord (f : Test) : Word := [(.bilinear false,mirror f),(.bilinear true,f)]

lemma connected_diagonal {f : Test} {s : ℝ} (hs : 0 < s) :
    connected (vacuumNumber (kin W)) (mirror (dilate s f)) (dilate s f) =
      vacuumNumber (kin W) (pairWord (dilate s f)) - (s:ℂ)^8 *
        (vacuumNumber (kin W) [(.bilinear false,mirror f)] *
         vacuumNumber (kin W) [(.bilinear true,f)]) := by
  rw [connected,pairWord,← dilate_mirror hs,onePoint_dilate W _ hs,onePoint_dilate W _ hs]
  ring

end ChargeLimit.Ordered
