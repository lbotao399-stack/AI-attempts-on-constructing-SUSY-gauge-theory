import FiniteTargetCorrelation
import CanonicalTranslationLimit

/-! Literal lifted sampling geometry of Paper.position. Its integer
representative lies in (-N/2,N/2], with the positive endpoint retained.
The antiperiodic seam is precisely after floor(N/2), from targetCut.
Both original and translated compact tests must live strictly inside the
same lifted box. For every tuple that wraps, BOTH sampled values vanish;
no interpolation or artificial periodization of a compact test is used. -/
set_option autoImplicit false
noncomputable section
open Paper Step17Prep Step17Prep.Finite Step18.Canonical
open scoped SchwartzMap Topology
namespace Step17Prep.NoWrap

variable {N : ℕ+} {k : ℕ}

def castVector (N : ℕ+) (d : Fin 4 → ℤ) : Paper.Lattice N := fun i => (d i : ZMod N.val)

def intUnit (μ : Fin 4) : Fin 4 → ℤ := Pi.single μ 1

@[simp] theorem castVector_unit (N : ℕ+) (μ : Fin 4) : castVector N (intUnit μ) = unitStep μ := by
  funext i
  by_cases h : i = μ <;> simp [castVector,intUnit,unitStep, h]

@[simp] theorem meshVector_apply (a : ℝ) (d : Fin 4 → ℤ) (i : Fin 4) :
    meshVector a d i = a*d i := rfl

@[simp] theorem position_apply (a : ℝ) (x : Paper.Lattice N) (i : Fin 4) :
    position a x i = a*(x i).valMinAbs := rfl

/-- The exact common sample map used by Target.latticeCorrelation. -/
def latticeSample (a : ℝ) (x : Fin k → Paper.Lattice N) : Configuration k := fun j => position a (x j)

/-- Strict interior on all four coordinates of every insertion; within-word
positions can coincide and no ordering is requested. -/
def Interior (N : ℕ+) (a : ℝ) (x : Configuration k) : Prop :=
  ∀ j μ, -a*(N.val:ℝ) < 2*x j μ ∧ 2*x j μ < a*(N.val:ℝ)

def Fits (N : ℕ+) (a : ℝ) (f : JointTest k) : Prop :=
  ∀ x ∈ tsupport f, Interior N a x

theorem Fits.nonzero {a : ℝ} {f : JointTest k} (h : Fits N a f) {x : Configuration k}
    (hx : f x ≠ 0) : Interior N a x := h x (subset_tsupport f hx)

/-- Actual no-wrap condition at the integer lifted sample, with the exact
half-open representative convention of ZMod.valMinAbs. -/
def NoWrapSamples (x : Fin k → Paper.Lattice N) (d : Fin 4 → ℤ) : Prop :=
  ∀ j μ, ((x j μ).valMinAbs+d μ)*2 ∈ Set.Ioc (-(N.val:ℤ)) (N.val:ℤ)

/-- Use the actual uniqueness theorem for the centred integer representative. -/
theorem valMinAbs_shift (x : ZMod N.val) (d : ℤ)
    (h : (x.valMinAbs+d)*2 ∈ Set.Ioc (-(N.val:ℤ)) (N.val:ℤ)) :
    (x+(d : ZMod N.val)).valMinAbs = x.valMinAbs+d := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨by rw [Int.cast_add,ZMod.coe_valMinAbs], h⟩

/-- Geometry of the actual sampled tuple, valid on each no-wrap displacement. -/
theorem sample_shift (a : ℝ) (x : Fin k → Paper.Lattice N) (d : Fin 4 → ℤ)
    (h : NoWrapSamples x d) : latticeSample a (fun j => x j+castVector N d) =
      fun j => latticeSample a x j + meshVector a d := by
  funext j
  ext μ
  change a*((x j μ + (d μ : ZMod N.val)).valMinAbs : ℝ) = a*((x j μ).valMinAbs : ℝ) + a*(d μ : ℝ)
  rw [valMinAbs_shift _ _ (h j μ), Int.cast_add, mul_add]

private theorem int_bounds_of_real {a : ℝ} (ha : 0<a) (z : ℤ)
    (h₁ : -a*(N.val:ℝ) < 2*(a*z)) (h₂ : 2*(a*z) < a*(N.val:ℝ)) :
    z*2 ∈ Set.Ioc (-(N.val:ℤ)) (N.val:ℤ) := by
  have hr1 : -(N.val:ℝ) < (z:ℝ)*2 := lt_of_mul_lt_mul_left (a := a) (by linarith only [h₁]) ha.le
  have hr2 : (z:ℝ)*2 < (N.val:ℝ) := lt_of_mul_lt_mul_left (a := a) (by linarith only [h₂]) ha.le
  constructor
  · exact_mod_cast hr1
  · exact_mod_cast hr2.le

/-- If the lifted forward displacement lies in the physical interior, it
cannot wrap. -/
theorem noWrap_of_forward_interior (a : ℝ) (ha : 0<a) (x : Fin k → Paper.Lattice N)
    (d : Fin 4 → ℤ) (h : Interior N a (fun j => latticeSample a x j + meshVector a d)) :
    NoWrapSamples x d := by
  intro j μ
  obtain ⟨h₁,h₂⟩ := h j μ
  have he : (latticeSample a x j + meshVector a d) μ = a*((x j μ).valMinAbs+d μ : ℤ) := by
    change a*((x j μ).valMinAbs : ℝ)+ a*(d μ : ℝ) = _
    rw [Int.cast_add,mul_add]
  rw [he] at h₁ h₂
  exact int_bounds_of_real ha _ h₁ h₂

/-- Inverse lift check: a nonzero translated profile at the wrapped sample
would force the original real preimage into the physical interior. That also
implies no wrap. -/
theorem noWrap_of_backward_interior (a : ℝ) (ha : 0<a) (x : Fin k → Paper.Lattice N)
    (d : Fin 4 → ℤ) (h : Interior N a (fun j => latticeSample a (fun i => x i+castVector N d) j - meshVector a d)) :
    NoWrapSamples x d := by
  intro j μ
  let y : ZMod N.val := x j μ + (d μ : ZMod N.val)
  obtain ⟨h₁,h₂⟩ := h j μ
  have he : (latticeSample a (fun i => x i+castVector N d) j - meshVector a d) μ = a*(y.valMinAbs-d μ : ℤ) := by
    change a*(y.valMinAbs : ℝ)-a*(d μ : ℝ) = _
    rw [Int.cast_sub,mul_sub]
  rw [he] at h₁ h₂
  have hr := int_bounds_of_real ha (y.valMinAbs-d μ) h₁ h₂
  have hx : (x j μ).valMinAbs = y.valMinAbs-d μ := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨?_,hr⟩
    rw [Int.cast_sub,ZMod.coe_valMinAbs]
    exact (add_sub_cancel_right (x j μ) (d μ : ZMod N.val)).symm
  rw [hx,sub_add_cancel]
  exact y.valMinAbs_mem_Ioc

/-- On every wrap tuple the original and translated compact-test samples are
both zero, provided both profiles lie in the strict physical interior. This
is the necessary zero-extension half of the signed AP sampled-profile law. -/
theorem wrapped_samples_zero (a : ℝ) (ha : 0<a) (d : Fin 4 → ℤ)
    (f : JointTest k) (hf : Fits N a f) (hg : Fits N a (translateTest (meshVector a d) f))
    (x : Fin k → Paper.Lattice N) (hwrap : ¬ NoWrapSamples x d) :
    f (latticeSample a x) = 0 ∧
      translateTest (meshVector a d) f (latticeSample a (fun j => x j+castVector N d)) = 0 := by
  constructor
  · by_contra h
    apply hwrap
    have ht : translateTest (meshVector a d) f (fun j => latticeSample a x j+meshVector a d) ≠ 0 := by
      rw [translateTest_apply]
      simpa only [add_sub_cancel_right] using h
    exact noWrap_of_forward_interior a ha x d (hg.nonzero ht)
  · by_contra h
    apply hwrap
    rw [translateTest_apply] at h
    exact noWrap_of_backward_interior a ha x d (hf.nonzero h)

/-- The sample relation for any sign which is one on nonwrapped tuples. For a
unit move that sign is precisely the locked Target wordSign. For arbitrary
moves this isolates the required winding-sign condition. -/
theorem sample_read_of_noWrap_sign (a : ℝ) (ha : 0<a) (d : Fin 4 → ℤ)
    (f : JointTest k) (hf : Fits N a f) (hg : Fits N a (translateTest (meshVector a d) f))
    (s : (Fin k → Paper.Lattice N) → ℂ) (hs : ∀ x, NoWrapSamples x d → s x = 1)
    (x : Fin k → Paper.Lattice N) :
    translateTest (meshVector a d) f (latticeSample a (fun j => x j+castVector N d)) = s x * f (latticeSample a x) := by
  by_cases h : NoWrapSamples x d
  · rw [sample_shift a x d h, translateTest_apply, hs x h, one_mul]
    simp only [add_sub_cancel_right]
  · obtain ⟨h₁,h₂⟩ := wrapped_samples_zero a ha d f hf hg x h
    rw [h₁,h₂,mul_zero]

/-- At the actual Target cut the representative equals floor(N/2), so a unit
forward displacement must wrap if its row begins at the cut. -/
theorem noWrap_unit_not_seam (x : Fin k → Paper.Lattice N) (μ : Fin 4)
    (h : NoWrapSamples x (intUnit μ)) (j : Fin k) : x j μ ≠ targetCut N μ := by
  intro he
  have hb := (h j μ).2
  have hv : (x j μ).valMinAbs = (N.val/2 : ℕ) := by
    rw [he]
    exact ZMod.valMinAbs_natCast_of_le_half le_rfl
  rw [hv] at hb
  simp only [intUnit,Pi.single_eq_same] at hb
  omega

/-- Unit nonwrap implies every factor of the literal ordered word has AP sign
one, including all fermion labels at coincident points. -/
theorem wordSign_unit_nonwrap (x : Fin k → Paper.Lattice N) (l : Fin k → Paper.Field)
    (μ : Fin 4) (h : NoWrapSamples x (intUnit μ)) : wordSign (targetCut N) μ l x = 1 := by
  unfold wordSign
  apply Finset.prod_eq_one
  intro j hj
  cases hlj : l j with
  | bilinear u => simp [fieldSign]
  | strength ρ σ α => simp [fieldSign,seam,noWrap_unit_not_seam x μ h j]

/-- Close the exact hread premise of the previously locked literal Target
unit-covariance theorem, not a surrogate Euclidean test. -/
theorem actual_unit_sample_read (a : ℝ) (ha : 0<a) (μ : Fin 4)
    (f : JointTest k) (hf : Fits N a f) (hg : Fits N a (translateTest (meshVector a (intUnit μ)) f))
    (l : Fin k → Paper.Field) (x : Fin k → Paper.Lattice N) :
    translateTest (meshVector a (intUnit μ)) f (fun j => position a (x j+unitStep μ)) =
      wordSign (targetCut N) μ l x * f (fun j => position a (x j)) := by
  have h := sample_read_of_noWrap_sign a ha (intUnit μ) f hf hg (wordSign (targetCut N) μ l)
      (fun x h => wordSign_unit_nonwrap x l μ h) x
  rw [castVector_unit] at h
  exact h

/-- The literal finite latticeCorrelation, not a different normalized source. -/
theorem latticeCorrelation_unit_noWrap (a β : ℝ) (ha : 0<a) (c : SU2 → ℝ) (μ : Fin 4)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : PreservesParity Z)
    (l : Fin k → Paper.Field) (f : JointTest k)
    (hf : Fits N a f) (hg : Fits N a (translateTest (meshVector a (intUnit μ)) f)) :
    latticeCorrelation (N := N) a β c Z l (translateTest (meshVector a (intUnit μ)) f) =
      latticeCorrelation (N := N) a β c Z l f :=
  latticeCorrelation_unit_covariant a β c μ Z hZ l f _ (actual_unit_sample_read a ha μ f hf hg l)

#print axioms valMinAbs_shift
#print axioms sample_shift
#print axioms noWrap_of_forward_interior
#print axioms noWrap_of_backward_interior
#print axioms wrapped_samples_zero
#print axioms sample_read_of_noWrap_sign
#print axioms noWrap_unit_not_seam
#print axioms actual_unit_sample_read
#print axioms latticeCorrelation_unit_noWrap
end Step17Prep.NoWrap
