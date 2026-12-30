import BoxWords
import CoeffBounds

/-! Fixed finite rank gives one jet order and constant over all actual
field label arrays, hence all positional subwords. This does not take a
supremum over the unbounded independent centers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
open Step17Prep.Log Step17Prep.Jet Step17Prep.TranslationAverage
open Step17Prep.JointDensity Step17Prep.JointRealization Step17Prep.JointUniform
namespace Step17Prep.CorrectedUniform

def jetWeight (m : ℕ) (a : Letter) : ℝ := jet m a.test

theorem jetWeight_nonneg (m : ℕ) (a : Letter) : 0≤jetWeight m a := apply_nonneg _ _

theorem weight_jet_nonneg (m : ℕ) (w : List Letter) : 0≤weight (jetWeight m) w := by
  apply List.prod_nonneg
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact jetWeight_nonneg m a

theorem jet_mono_le (m n : ℕ) (h : m≤n) (f : JointTest 1) : jet m f ≤ jet n f := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro i hi
  exact Seminorm.le_finset_sup_apply
    (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))

theorem weight_labelList (m : ℕ) {k : ℕ} (a : Fin k→Paper.Field) (f : Fin k→JointTest 1) :
    weight (jetWeight m) (labelList a f)=∏j,jet m (f j) := by
  simp [weight,jetWeight,labelList,List.map_ofFn,List.prod_ofFn]

theorem boxWord_labelList {k : ℕ} (a : Fin k→Paper.Field) (f : Fin k→JointTest 1)
    (v : Configuration k) (h : ∀j x,x∈tsupport (f j)→∀μ,|x 0 μ-v j μ|≤8) :
    BoxWord (labelList a f) := by
  intro b hb
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  exact ⟨v j,h j⟩

/-- Finite discrete label family for all ranks <= N. Field has actual
Fintype instance (two bilinears and 4^3 strength labels). -/
abbrev RankLabels (N : ℕ) := Σ k : Fin (N+1), Fin k.val → Paper.Field

def rankOrder {F : Coeff Letter} (h : UniformTranslatedProductBound F) (N : ℕ) : ℕ :=
  Finset.univ.sup (fun i : RankLabels N=>h.order i.1.val i.2)

def rankConstant {F : Coeff Letter} (h : UniformTranslatedProductBound F) (N : ℕ) : ℝ :=
  ∑i : RankLabels N,h.constant i.1.val i.2

theorem rankConstant_nonneg {F : Coeff Letter} (h : UniformTranslatedProductBound F) (N : ℕ) :
    0≤rankConstant h N := Finset.sum_nonneg fun _ _=>h.nonneg _ _

theorem rankOrder_ge {F : Coeff Letter} (h : UniformTranslatedProductBound F) {N k : ℕ}
    (hk : k≤N) (a : Fin k→Paper.Field) : h.order k a≤rankOrder h N := by
  let i : RankLabels N := ⟨⟨k,Nat.lt_succ_of_le hk⟩,a⟩
  exact Finset.le_sup (f:=fun j : RankLabels N=>h.order j.1.val j.2) (b:=i) (Finset.mem_univ _)

theorem rankConstant_ge {F : Coeff Letter} (h : UniformTranslatedProductBound F) {N k : ℕ}
    (hk : k≤N) (a : Fin k→Paper.Field) : h.constant k a≤rankConstant h N := by
  let i : RankLabels N := ⟨⟨k,Nat.lt_succ_of_le hk⟩,a⟩
  exact Finset.single_le_sum (f:=fun j : RankLabels N=>h.constant j.1.val j.2)
    (fun j _=>h.nonneg _ _) (Finset.mem_univ i)

theorem boxWord_bound {F : Coeff Letter} (h : UniformTranslatedProductBound F) (N : ℕ)
    (w : List Letter) (hw : w.length≤N) (hb : BoxWord w) :
    ‖F w‖≤rankConstant h N*weight (jetWeight (rankOrder h N)) w := by
  let a : Fin w.length→Paper.Field := fun j=>(w.get j).label
  let f : Fin w.length→JointTest 1 := fun j=>(w.get j).test
  have he : labelList a f=w := by
    unfold labelList a f
    change List.ofFn (fun j => w.get j) = w
    exact List.ofFn_get w
  have hc : ∀j,∃ v : Paper.Space,∀x∈tsupport (f j),∀μ,|x 0 μ-v μ|≤8 :=
    fun j=>hb (w.get j) (List.get_mem _ _)
  choose v hv using hc
  have hh := h.bound w.length a v f hv
  have hfinal := hh.trans (mul_le_mul
    (rankConstant_ge h hw a) (Finset.prod_le_prod (fun _ _=>apply_nonneg _ _)
      (fun j _=>jet_mono_le _ _ (rankOrder_ge h hw a) _))
    (Finset.prod_nonneg fun _ _=>apply_nonneg _ _) (rankConstant_nonneg h N))
  rw [←weight_labelList (rankOrder h N) a f,he] at hfinal
  exact hfinal

/-- Restrict to independent fixed boxes. The old source really supplies
the rank bound; the zero elsewhere is only for reuse of the exact
convolution estimates, never an asserted physical coefficient. -/
theorem boxRestrict_profileBound {F : Coeff Letter} (h : UniformTranslatedProductBound F)
    (N : ℕ) : ProfileBound (jetWeight (rankOrder h N)) N (rankConstant h N) (boxRestrict F) := by
  intro w hw
  by_cases hb : BoxWord w
  · rw [boxRestrict_at _ _ hb]
    exact boxWord_bound h N w hw hb
  · rw [boxRestrict_zero _ _ hb,norm_zero]
    exact mul_nonneg (rankConstant_nonneg h N) (weight_jet_nonneg _ _)

theorem jetWeight_translate (m : ℕ) (v : Paper.Space) (a : Letter) :
    jetWeight m (translateLetter v a)=jetWeight m a := jet_translate m v a.test

theorem weight_translate (m : ℕ) (v : Paper.Space) (w : List Letter) :
    weight (jetWeight m) (w.map (translateLetter v))=weight (jetWeight m) w := by
  unfold weight
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact jetWeight_translate m v a

end Step17Prep.CorrectedUniform
