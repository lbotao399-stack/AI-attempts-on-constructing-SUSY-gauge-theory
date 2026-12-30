import CommonBox
import Step16CompactBinding

/-! Glue the exact local physical kernels to a genuine linear functional on
all compact joint tests. Strict scaling choices and local bound witnesses
are immaterial by the proved physicalKernel_compatible theorem. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Filter Set Step18.Canonical Step17Prep.Product Step17Prep.Exponent
open Step17Prep.JointDensity Step17Prep.JointDensity.Port Step16Joint
namespace Step17Prep.JointRealization

/-- Common strict scale for all configurations in one compact set. -/
theorem compact_set_scale {k : ℕ} (K : Set (Configuration k)) (hK : IsCompact K) :
    ∃ s : ℝ,0<s ∧ ∀x∈K,∀j,x j∈pointOpen s := by
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  let s : ℝ := (8*(|B|+1))⁻¹
  have hs : 0<s := by dsimp [s]; positivity
  refine ⟨s,hs,?_⟩
  intro x hx j μ
  have hc : |x j μ|≤|B| := by
    rw [←Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le _ _).trans (norm_le_pi_norm x _)).trans ((hB x hx).trans (le_abs_self _))
  change |s*x j μ|<(1:ℝ)/4
  rw [abs_mul,abs_of_nonneg hs.le]
  apply (mul_le_mul_of_nonneg_left hc hs.le).trans_lt
  dsimp [s]
  rw [inv_mul_eq_div]
  exact (div_lt_iff₀ (by positivity : 0<8*(|B|+1))).mpr (by linarith [abs_nonneg B])

/-- Exact local evaluation of a compact test in any valid strict box, using
chosen source bound witnesses for that box. -/
def localRead (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (hk : 0<k) (a : Fin k→Paper.Field) (f : compactTests k)
    (s : ℝ) (hs : 0<s) (hfit : ∀x∈tsupport (f : JointTest k),∀j,x j∈pointOpen s) : ℂ :=
  physicalKernel F hF hk a s hs.ne' (chooseLocalData F hB a s hs.ne')
    ⟨f.val,in_physicalBox s hs.ne' f.val (fun x hx j=>pointOpen_subset s (hfit x hx j))⟩

/-- Select a strict box for each compact test. The choice has no effect on
its value; the following theorem proves compatibility for all choices. -/
def compactValue (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (hk : 0<k) (a : Fin k→Paper.Field) (f : compactTests k) : ℂ :=
  let h := exists_strict_scale f.val f.property
  localRead F hF hB hk a f h.choose h.choose_spec.1 h.choose_spec.2

theorem compactValue_local (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (hk : 0<k) (a : Fin k→Paper.Field) (f : compactTests k)
    (s : ℝ) (hs : 0<s) (hfit : ∀x∈tsupport (f : JointTest k),∀j,x j∈pointOpen s) :
    compactValue F hF hB hk a f=localRead F hF hB hk a f s hs hfit := by
  let h := exists_strict_scale f.val f.property
  exact physicalKernel_compatible F hF hk a h.choose s h.choose_spec.1.ne' hs.ne'
    (chooseLocalData F hB a h.choose h.choose_spec.1.ne') (chooseLocalData F hB a s hs.ne')
      f.val f.property h.choose_spec.2 hfit

/-- A genuine global-on-compact linear functional, not a choice of unrelated
local evaluations. Additivity uses a common strict scale of the two compact
supports, and the support of their sum lies in the union. -/
def compactKernelPos (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (hk : 0<k) (a : Fin k→Paper.Field) : compactTests k →ₗ[ℂ] ℂ where
  toFun f := compactValue F hF hB hk a f
  map_add' f g := by
    obtain ⟨s,hs,hfit⟩ := compact_set_scale (tsupport (f : JointTest k) ∪ tsupport (g : JointTest k)) (f.property.union g.property)
    have hf : ∀x∈tsupport (f : JointTest k),∀j,x j∈pointOpen s := fun x hx=>hfit x (Or.inl hx)
    have hg : ∀x∈tsupport (g : JointTest k),∀j,x j∈pointOpen s := fun x hx=>hfit x (Or.inr hx)
    have hfg : ∀x∈tsupport (↑(f+g) : JointTest k),∀j,x j∈pointOpen s := fun x hx=>hfit x (tsupport_add (f : JointTest k) (g : JointTest k) hx)
    rw [compactValue_local F hF hB hk a (f+g) s hs hfg,compactValue_local F hF hB hk a f s hs hf,compactValue_local F hF hB hk a g s hs hg]
    unfold localRead
    exact (physicalKernel F hF hk a s hs.ne' (chooseLocalData F hB a s hs.ne')).map_add
      (⟨f.val,in_physicalBox s hs.ne' f.val (fun x hx j=>pointOpen_subset s (hf x hx j))⟩)
      (⟨g.val,in_physicalBox s hs.ne' g.val (fun x hx j=>pointOpen_subset s (hg x hx j))⟩)
  map_smul' c f := by
    obtain ⟨s,hs,hfit⟩ := exists_strict_scale f.val f.property
    have hf : ∀x∈tsupport (↑(c•f) : JointTest k),∀j,x j∈pointOpen s := fun x hx=>hfit x (tsupport_smul_subset_right (fun _ : Configuration k => c) (f : JointTest k) hx)
    rw [compactValue_local F hF hB hk a (c•f) s hs hf,compactValue_local F hF hB hk a f s hs hfit]
    unfold localRead
    exact (physicalKernel F hF hk a s hs.ne' (chooseLocalData F hB a s hs.ne')).map_smul c
      (⟨f.val,in_physicalBox s hs.ne' f.val (fun x hx j=>pointOpen_subset s (hfit x hx j))⟩)

/-- The zero-position profile is a scalar (empty product), evaluated with
the same actual source's constant coefficient. -/
def compactKernelZero (F : Coeff Letter) : compactTests 0 →ₗ[ℂ] ℂ where
  toFun f := F [] * (f : JointTest 0) 0
  map_add' f g := by simp [mul_add]
  map_smul' c f := by simp [smul_eq_mul,mul_left_comm]

/-- Actual compact joint source on every physical label list, including the
vacuum constant, from local product input only. -/
def compactKernel (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (a : Fin k→Paper.Field) : compactTests k →ₗ[ℂ] ℂ := by
  by_cases hk : k=0
  · subst k; exact compactKernelZero F
  · exact compactKernelPos F hF hB (Nat.pos_of_ne_zero hk) a

@[simp] theorem compactKernel_pos (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (hk : 0<k) (a : Fin k→Paper.Field) :
    compactKernel F hF hB a = compactKernelPos F hF hB hk a := by
  unfold compactKernel
  rw [dif_neg (Nat.ne_of_gt hk)]

@[simp] theorem compactKernel_zero (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    (a : Fin 0→Paper.Field) : compactKernel F hF hB a = compactKernelZero F := by
  unfold compactKernel; simp

/-- A finite compact family of one-point profiles admits a common strict
physical box. -/
theorem compact_factors_scale {k : ℕ} (g : Fin k→OneTest) (hg : ∀j,HasCompactSupport (g j)) :
    ∃ s : ℝ,0<s ∧ ∀j,tsupport (g j)⊆pointOpen s := by
  let K : Set Paper.Space := ⋃j,tsupport (g j)
  have hK : IsCompact K := isCompact_iUnion (fun j=>(hg j).isCompact)
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  let s : ℝ := (8*(|B|+1))⁻¹
  have hs : 0<s := by dsimp [s]; positivity
  refine ⟨s,hs,?_⟩
  intro j x hx μ
  have hc : |x μ|≤|B| := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x μ).trans ((hB x (mem_iUnion.mpr ⟨j,hx⟩)).trans (le_abs_self _))
  change |s*x μ|<(1:ℝ)/4
  rw [abs_mul,abs_of_nonneg hs.le]
  apply (mul_le_mul_of_nonneg_left hc hs.le).trans_lt
  dsimp [s]
  rw [inv_mul_eq_div]
  exact (div_lt_iff₀ (by positivity : 0<8*(|B|+1))).mpr (by linarith [abs_nonneg B])

/-- The glued compact distribution matches every actual compact product
representation. In particular finite sums with more than one product
representation yield the same value by its proved linearity. -/
theorem compactKernel_product (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (a : Fin k→Paper.Field) (g : Fin k→OneTest) (hg : ∀j,HasCompactSupport (g j))
    (f : compactTests k) (hp : ∀x,(f : JointTest k) x=∏j,g j (x j)) :
    compactKernel F hF hB a f=F (productList a g) := by
  classical
  by_cases hk : k=0
  · subst k
    rw [compactKernel_zero]
    change F [] * (f : JointTest 0) 0 = F []
    rw [hp]; simp
  · have hk' := Nat.pos_of_ne_zero hk
    obtain ⟨s,hs,hgs⟩ := compact_factors_scale g hg
    have hfit : ∀x∈tsupport (f : JointTest k),∀j,x j∈pointOpen s := by
      intro x hx j
      have hsub : tsupport (f : JointTest k)⊆(fun y : Configuration k=>y j) ⁻¹' tsupport (g j) := by
        apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_apply j))
        intro y hy
        apply subset_tsupport _
        by_contra hz
        exact hy (by rw [hp]; exact Finset.prod_eq_zero (Finset.mem_univ j) (Function.notMem_support.mp hz))
      exact hgs j (hsub hx)
    rw [compactKernel_pos F hF hB hk' a]
    change compactValue F hF hB hk' a f = _
    rw [compactValue_local F hF hB hk' a f s hs hfit]
    exact physicalKernel_product F hF hk' a s hs.ne' (chooseLocalData F hB a s hs.ne') g
      (fun j=>(hgs j).trans (pointOpen_subset s)) _ hp

#print axioms compactValue_local
#print axioms compactKernelPos
#print axioms compactKernel
#print axioms compactKernel_product
end Step17Prep.JointRealization
