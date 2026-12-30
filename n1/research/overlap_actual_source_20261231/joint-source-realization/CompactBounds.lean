import HierarchyRealization

/-! A quantitative local distribution bound on every compact physical joint
support. Constants may depend on the support and label list; that distinction
prevents upgrading arbitrary compact bounds to a uniform temperedness claim. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Filter Set Step18.Canonical Step16Joint Step17Prep.Product Step17Prep.Exponent
open Step17Prep.JointDensity Step17Prep.JointDensity.Port
namespace Step17Prep.JointRealization

/-- Supremum of unweighted derivative seminorms through r on the original
joint physical test space (not individually factored profiles). -/
def jointJet (k r : ℕ) : Seminorm ℂ (JointTest k) :=
  (Finset.range (r+1)).sup (SchwartzMap.seminorm ℂ 0)

theorem jointJet_deriv {k r j : ℕ} (hj : j≤r) (f : JointTest k) (x : Configuration k) :
    ‖iteratedFDeriv ℝ j (⇑f) x‖ ≤ jointJet k r f :=
  (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x).trans
    (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- Pulling into the flat local box costs only the true finite-order operator
norm of the exact inverse scaling/coordinate map. -/
theorem flattenTest_jet {k : ℕ} (s : ℝ) (hs : s≠0) (r : ℕ) (f : JointTest k) :
    jetMax (4*k) r (flattenTest k s hs f) ≤ (max 1 ‖(scaledFlat k s hs).symm.toContinuousLinearMap‖)^r * jointJet k r f := by
  apply Seminorm.finset_sup_apply_le (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro n hn
  apply SchwartzMap.seminorm_le_bound ℂ 0 n _ (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro x
  rw [pow_zero,one_mul]
  let L := (scaledFlat k s hs).symm.toContinuousLinearMap
  change ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ (max 1 ‖L‖)^r * jointJet k r f
  rw [L.iteratedFDeriv_comp_right (f.smooth n) x le_rfl]
  have hnr : n≤r := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (⇑f) (L x)‖ * ∏ _ : Fin n, ‖L‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ n (⇑f) (L x)‖ * ‖L‖^n := by simp
    _ ≤ jointJet k r f * (max 1 ‖L‖)^r := by
      apply mul_le_mul (jointJet_deriv hnr f (L x)) _ (by positivity) (apply_nonneg _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hnr)
    _ = _ := by ring

/-- At each fixed compact support K, there is one finite jet order and one
bound for ALL compact joint tests supported in K. This is a genuine local
distribution estimate for the constructed compact joint source. -/
theorem compactKernel_localBound (F : Coeff Letter) (hF : ProfileLinear F) (hB : SourceLocalBounds F)
    {k : ℕ} (a : Fin k→Paper.Field) (K : Set (Configuration k)) (hK : IsCompact K) :
    ∃ r : ℕ, ∃ B : ℝ,0≤B ∧ ∀ f : compactTests k,tsupport (f : JointTest k)⊆K →
      ‖compactKernel F hF hB a f‖≤B*jointJet k r f := by
  by_cases hk : k=0
  · subst k
    refine ⟨0,‖F []‖,norm_nonneg _,?_⟩
    intro f hf
    rw [compactKernel_zero]
    change ‖F []*(f : JointTest 0) 0‖≤‖F []‖*jointJet 0 0 f
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using jointJet_deriv (le_rfl : 0≤0) (f : JointTest 0) 0
  · have hk' := Nat.pos_of_ne_zero hk
    obtain ⟨s,hs,hfit⟩ := compact_set_scale K hK
    let d := chooseLocalData F hB a s hs.ne'
    let r := k*d.order+4*k+2
    obtain ⟨B,hB0,hbound⟩ := boxKernel_bound hk' (flatMulti F hF a s hs.ne') d.order _
      (mul_nonneg d.nonneg (by positivity)) (flatMulti_bound F hF a s hs.ne' d.order d.constant d.nonneg d.bound)
    refine ⟨r,B*(max 1 ‖(scaledFlat k s hs.ne').symm.toContinuousLinearMap‖)^r,by positivity,?_⟩
    intro f hf
    have hfFit : ∀x∈tsupport (f : JointTest k),∀j,x j∈pointOpen s := fun x hx=>hfit x (hf hx)
    rw [compactKernel_pos F hF hB hk' a]
    change ‖compactValue F hF hB hk' a f‖≤_
    rw [compactValue_local F hF hB hk' a f s hs hfFit]
    let w : PhysicalBox k s hs.ne' := ⟨f.val,in_physicalBox s hs.ne' f.val (fun x hx j=>pointOpen_subset s (hfFit x hx j))⟩
    change ‖physicalKernel F hF hk' a s hs.ne' d w‖≤_
    calc
      _ ≤ B*jetMax (4*k) r (flattenTest k s hs.ne' f.val) := hbound (flattenInto s hs.ne' w)
      _ ≤ B*((max 1 ‖(scaledFlat k s hs.ne').symm.toContinuousLinearMap‖)^r*jointJet k r f) :=
        mul_le_mul_of_nonneg_left (flattenTest_jet s hs.ne' r f.val) hB0
      _ = _ := by ring

#print axioms flattenTest_jet
#print axioms compactKernel_localBound
end Step17Prep.JointRealization
