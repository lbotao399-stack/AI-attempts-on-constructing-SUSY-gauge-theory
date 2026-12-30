import PhysicalMultilinear

/-! The constructed fixed-box joint linear distribution on the actual
canonical joint test carrier and original source labels. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Filter Set Step18.Canonical Step17Prep.Product Step17Prep.Exponent
open Step17Prep.JointDensity Step17Prep.JointDensity.Port Step17Prep.Jet
namespace Step17Prep.JointRealization

/-- Actual local source property: for every fixed label list and compact
one-test support there is a (possibly support-dependent) jet bound. -/
def SourceLocalBounds (F : Coeff Letter) : Prop :=
  ∀ labels K, IsCompact K → ∃ m : ℕ,∃ C : ℝ,0≤C ∧ FixedWordBound F labels K (jet m) C

/-- Point support sets for a nonzero scale. -/
def pointBox (s : ℝ) : Set Paper.Space := {x | ∀ μ, |s*x μ|≤(1:ℝ)/4}
def pointOpen (s : ℝ) : Set Paper.Space := {x | ∀ μ, |s*x μ|<(1:ℝ)/4}

theorem pointBox_closed (s : ℝ) : IsClosed (pointBox s) := by
  rw [show pointBox s = ⋂ μ, (fun x : Paper.Space => |s*x μ|) ⁻¹' Iic ((1:ℝ)/4) by ext x; simp [pointBox]]
  exact isClosed_iInter (fun i => isClosed_Iic.preimage ((continuous_const.mul (by fun_prop : Continuous fun x : Paper.Space=>x i)).abs))

theorem pointOpen_open (s : ℝ) : IsOpen (pointOpen s) := by
  rw [show pointOpen s = ⋂ μ, (fun x : Paper.Space => |s*x μ|) ⁻¹' Iio ((1:ℝ)/4) by ext x; simp [pointOpen]]
  exact isOpen_iInter_of_finite (fun i => isOpen_Iio.preimage ((continuous_const.mul (by fun_prop : Continuous fun x : Paper.Space=>x i)).abs))

theorem pointOpen_subset (s : ℝ) : pointOpen s⊆pointBox s := fun _ h μ=>(h μ).le

/-- Pull a joint test into the unit flat box, by the exact joint coordinate
map. -/
def flattenTest (k : ℕ) (s : ℝ) (hs : s≠0) : JointTest k →L[ℂ] FlatTest (4*k) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledFlat k s hs).symm

def PhysicalBox (k : ℕ) (s : ℝ) (hs : s≠0) : Submodule ℂ (JointTest k) :=
  (BoxTest (4*k)).comap (flattenTest k s hs).toLinearMap

/-- Any joint test supported in the product of the closed physical point
boxes lies in the actual flat box domain. -/
theorem in_physicalBox {k : ℕ} (s : ℝ) (hs : s≠0) (f : JointTest k)
    (hf : ∀x∈tsupport f,∀j,x j∈pointBox s) : f∈PhysicalBox k s hs := by
  intro y hy q
  let e := scaledFlat k s hs
  have h : e.symm y ∈ tsupport f := tsupport_comp_subset_preimage f e.symm.continuous hy
  have he : y q = s*(e.symm y) (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1 := by
    calc
      _ = e (e.symm y) q := congrArg (fun z => z q) (e.apply_symm_apply y).symm
      _ = _ := rfl
  rw [he]
  exact hf _ h _ _

/-- Every compact physical joint test fits strictly into some physical box.
Use half of the scale needed for the closed middle box to obtain slack. -/
theorem exists_strict_scale {k : ℕ} (f : JointTest k) (hf : HasCompactSupport f) :
    ∃ s : ℝ,0<s ∧ ∀x∈tsupport f,∀j,x j∈pointOpen s := by
  obtain ⟨B,hB⟩ := hf.isCompact.isBounded.exists_norm_le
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
  apply (div_lt_iff₀ (by positivity : 0<8*(|B|+1))).mpr
  linarith [abs_nonneg B]

/-- Exact local finite jet data selected from the actual source law on that
physical box, rather than assuming the corrected joint limit already exists. -/
structure LocalData (F : Coeff Letter) {k : ℕ} (a : Fin k→Paper.Field) (s : ℝ) (hs : s≠0) where
  order : ℕ
  constant : ℝ
  nonneg : 0≤constant
  bound : FixedWordBound F (List.ofFn a) (physicalOuter s hs) (jet order) constant

def chooseLocalData (F : Coeff Letter) (hB : SourceLocalBounds F) {k : ℕ}
    (a : Fin k→Paper.Field) (s : ℝ) (hs : s≠0) : LocalData F a s hs := by
  classical
  let h := hB (List.ofFn a) (physicalOuter s hs) (physicalOuter_compact s hs)
  exact ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2⟩

/-- The same coordinate pullback into the genuine joint submodule. -/
def flattenInto {k : ℕ} (s : ℝ) (hs : s≠0) : PhysicalBox k s hs →ₗ[ℂ] BoxTest (4*k) :=
  ((flattenTest k s hs).toLinearMap.comp (PhysicalBox k s hs).subtype).codRestrict _ (fun f=>f.property)

/-- Actual local kernel in physical coordinates, on a genuine compact
Schwartz submodule of the actual field-labeled canonical source. -/
def physicalKernel (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ} (hk : 0<k) (a : Fin k→Paper.Field)
    (s : ℝ) (hs : s≠0) (d : LocalData F a s hs) : PhysicalBox k s hs →ₗ[ℂ] ℂ :=
  (boxKernel hk (flatMulti F hF a s hs) d.order _ (mul_nonneg d.nonneg (by positivity))
      (flatMulti_bound F hF a s hs d.order d.constant d.nonneg d.bound)).comp (flattenInto s hs)

/-- Compose with an inverse scale on one-point factors, returning the actual
physical point profile to the flat unit cell. -/
def flattenFactor (s : ℝ) (hs : s≠0) (g : OneTest) : FlatTest 4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledPoint s hs).symm g

theorem factor_in_box (s : ℝ) (hs : s≠0) (g : OneTest) (hg : tsupport g⊆pointBox s) :
    flattenFactor s hs g ∈ BoxTest 4 := by
  intro y hy μ
  let e := scaledPoint s hs
  have h : e.symm y ∈ tsupport g := tsupport_comp_subset_preimage g e.symm.continuous hy
  have he : y μ=s*(e.symm y) μ := by
    calc
      _ = e (e.symm y) μ := congrArg (fun z => z μ) (e.apply_symm_apply y).symm
      _ = _ := rfl
  rw [he]
  exact hg h μ

@[simp] theorem liftFlat_flattenFactor (s : ℝ) (hs : s≠0) (g : OneTest) :
    liftFlat s hs (flattenFactor s hs g) = liftOne g := by
  ext x
  change g ((scaledPoint s hs).symm (scaledPoint s hs (x 0)))=g (x 0)
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Local kernel agrees on every actual compact one-point product test with
the source's exact ordered physical coefficients. -/
theorem physicalKernel_product (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ} (hk : 0<k)
    (a : Fin k→Paper.Field) (s : ℝ) (hs : s≠0) (d : LocalData F a s hs)
    (g : Fin k→OneTest) (hg : ∀j,tsupport (g j)⊆pointBox s)
    (f : PhysicalBox k s hs) (hp : ∀x,(f : JointTest k) x=∏j,g j (x j)) :
    physicalKernel F hF hk a s hs d f = F (productList a g) := by
  let h (j : Fin k) : BoxTest 4 := ⟨flattenFactor s hs (g j),factor_in_box s hs _ (hg j)⟩
  have he (y : Fin (4*k)→ℝ) :
      (flattenInto s hs f : FlatTest (4*k)) y=∏j,(h j : FlatTest 4) (Step16Joint.positionBlock y j) := by
    let e := scaledFlat k s hs
    change (f : JointTest k) (e.symm y) = ∏j,g j ((scaledPoint s hs).symm (Step16Joint.positionBlock y j))
    rw [hp]
    apply Finset.prod_congr rfl
    intro j hj
    have hblock := scaledFlat_block s hs (e.symm y) j
    change Step16Joint.positionBlock (e (e.symm y)) j = scaledPoint s hs ((e.symm y) j) at hblock
    rw [e.apply_symm_apply] at hblock
    rw [hblock,ContinuousLinearEquiv.symm_apply_apply]
  unfold physicalKernel
  rw [LinearMap.comp_apply,boxKernel_product _ _ _ _ _ _ h _ he,flatMulti_apply]
  have hl : labelList a (fun j=>liftFlat s hs (h j : FlatTest 4)) = productList a g := by
    unfold labelList productList
    congr 1
    funext j
    change Letter.mk (a j) (liftFlat s hs (flattenFactor s hs (g j))) = Letter.mk (a j) (liftOne (g j))
    rw [liftFlat_flattenFactor]
  rw [hl]

/-- The local kernel is continuous on its induced physical box test topology.
This is a local estimate, not global temperedness. -/
theorem physicalKernel_continuous (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ} (hk : 0<k)
    (a : Fin k→Paper.Field) (s : ℝ) (hs : s≠0) (d : LocalData F a s hs) :
    Continuous (physicalKernel F hF hk a s hs d) := by
  let L := physicalKernel F hF hk a s hs d
  obtain ⟨B,hB,hbound⟩ := boxKernel_bound hk (flatMulti F hF a s hs) d.order _ (mul_nonneg d.nonneg (by positivity))
      (flatMulti_bound F hF a s hs d.order d.constant d.nonneg d.bound)
  have hL (f : PhysicalBox k s hs) : ‖L f‖≤B*jetMax (4*k) (k*d.order+4*k+2) (flattenTest k s hs f.val) := hbound (flattenInto s hs f)
  apply continuous_of_continuousAt_zero L
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Continuous (fun f : PhysicalBox k s hs=>B*jetMax (4*k) (k*d.order+4*k+2) (flattenTest k s hs f.val)) :=
    continuous_const.mul ((jetMax_continuous _ _).comp ((flattenTest k s hs).continuous.comp continuous_subtype_val))
  have hh := ht.continuousAt (x:=0).tendsto
  simp only [Submodule.coe_zero,map_zero,mul_zero] at hh
  exact squeeze_zero (fun f=>norm_nonneg _) hL hh

#print axioms exists_strict_scale
#print axioms in_physicalBox
#print axioms physicalKernel
#print axioms physicalKernel_product
#print axioms physicalKernel_continuous
end Step17Prep.JointRealization
