import XuGap.Sprint03Quaternion

/-! The quadratic tube, first inverse moment and its truncation error
for a signed density on one genuine normalized SU(2) Haar factor. -/
noncomputable section
open MeasureTheory TopologicalSpace
open scoped Quaternion
namespace XuGap.Sprint03.Link

attribute [local instance] compactS3
local instance measS3 : MeasurableSpace S3 := borel S3
local instance borelS3 : BorelSpace S3 := ⟨rfl⟩
local instance topS3 : IsTopologicalGroup S3 where
  continuous_mul := continuous_mul
  continuous_inv := (continuous_subtype_val.star).subtype_mk (fun q => q⁻¹.property)

def whole : PositiveCompacts S3 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
def haar : Measure S3 := Measure.haarMeasure whole

theorem probability : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self⟩
attribute [local instance] probability
theorem left : haar.IsMulLeftInvariant := by unfold haar; infer_instance
attribute [local instance] left
theorem right : haar.IsMulRightInvariant := by
  refine ⟨fun g => Eq.symm ?_⟩
  apply (Measure.haarMeasure_eq_iff whole _).mpr
  change haar.map (· * g) Set.univ = 1
  rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]
attribute [local instance] right

/-- For rank two choose z=0. For rank three take z=q.imK. -/
def radius (z : S3 → ℝ) (q : S3) := Real.sqrt (u q ^ 2 + v q ^ 2 + z q ^ 2)

theorem radius_cont {z : S3 → ℝ} (hz : Continuous z) : Continuous (radius z) :=
  ((((plane_i haar).1.val.pow 2).add ((plane_j haar).1.val.pow 2)).add (hz.pow 2)).sqrt

theorem radius_proj (z : S3 → ℝ) (q : S3) :
    |u q| ≤ radius z q ∧ |v q| ≤ radius z q := by
  unfold radius
  constructor <;> apply Real.le_sqrt_of_sq_le <;>
    nlinarith [sq_abs (u q), sq_abs (v q), sq_nonneg (u q), sq_nonneg (v q), sq_nonneg (z q)]

variable {G D E K U V z : S3 → ℝ}

def price (G D E K U V : S3 → ℝ) :=
  64 * (Real.pi / 2) ^ 2 * jetPrice haar G D E K U V

theorem private_tube
    (a : Along (X haar) G D) (aa : Along (X haar) D U)
    (b : Along (Y haar) G E) (bb : Along (Y haar) E V) (k : Along (Y haar) D K)
    (cap : ∀ q, G q ≠ 0 → 1 / 2 ≤ w q) (hz : Continuous z) (s : ℝ) (hs : 0 < s) :
    (∫ q in {q | radius z q ≤ s}, |G q| ∂haar) ≤ price G D E K U V * s ^ 2 :=
  signed_tube a aa b bb k (plane_i haar).1 (plane_i haar).2 (plane_j haar).1
    (plane_j haar).2 (fun t q => (rotate_i t q).2.2) (fun t q => (rotate_j t q).2.2)
    cap unit_coords (radius_cont hz).measurable (radius_proj z) s hs

theorem private_inverse
    (a : Along (X haar) G D) (aa : Along (X haar) D U)
    (b : Along (Y haar) G E) (bb : Along (Y haar) E V) (k : Along (Y haar) D K)
    (cap : ∀ q, G q ≠ 0 → 1 / 2 ≤ w q) (hz : Continuous z) {R : ℝ} (hR : 0 < R) :
    Integrable (fun q => |G q| / radius z q) haar ∧
    (∫ q in {q | 0 < radius z q ∧ radius z q ≤ R}, |G q| / radius z q ∂haar) ≤
      4 * price G D E K U V * R ∧
    (∫ q, |G q| / radius z q ∂haar) ≤
      4 * price G D E K U V * R + (∫ q, |G q| ∂haar) / R := by
  have ht := private_tube a aa b bb k cap hz
  have hr (q) : 0 ≤ radius z q := Real.sqrt_nonneg _
  have hg := compact_L1 haar a.val.abs
  have hm := (radius_cont hz).measurable
  have hi := inverse_L1 hg (fun _ => abs_nonneg _) hm hr ht hR
  exact ⟨hi.1, (inverse_tail hg (fun _ => abs_nonneg _) hm hr ht hR).2, hi.2⟩

end XuGap.Sprint03.Link
#print axioms XuGap.Sprint03.Link.measS3
#print axioms XuGap.Sprint03.Link.borelS3
#print axioms XuGap.Sprint03.Link.topS3
#print axioms XuGap.Sprint03.Link.whole
#print axioms XuGap.Sprint03.Link.haar
#print axioms XuGap.Sprint03.Link.probability
#print axioms XuGap.Sprint03.Link.left
#print axioms XuGap.Sprint03.Link.right
#print axioms XuGap.Sprint03.Link.radius
#print axioms XuGap.Sprint03.Link.radius_cont
#print axioms XuGap.Sprint03.Link.radius_proj
#print axioms XuGap.Sprint03.Link.price
#print axioms XuGap.Sprint03.Link.private_tube
#print axioms XuGap.Sprint03.Link.private_inverse
