import ProductAgreement
import SourceLocalModulus

/-! Bind the actual fixed-label ordered source coefficients to multilinear
flat-box maps via exact physical coordinate equivalences. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators ContDiff
open Filter Set Step18.Canonical Step16Joint Step17Prep.Product Step17Prep.Exponent
open Step17Prep.JointDensity Step17Prep.JointDensity.Port Step17Prep.Jet
namespace Step17Prep.JointRealization

/-- Every fixed profile slot occurs exactly once in the ordered source list,
including repeated field labels. Changing it only changes that list slot. -/
theorem ofFn_update_slot {A : Type} {k : ℕ} (a : Fin k→A) (i : Fin k) :
    ∃ pre post : List A, ∀ x : A, List.ofFn (Function.update a i x)=pre++x::post := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨[],List.ofFn (fun j : Fin k=>a j.succ),?_⟩
      intro x
      rw [List.ofFn_succ]
      simp
    · obtain ⟨pre,post,h⟩ := ih (fun j : Fin k=>a j.succ) j
      refine ⟨a 0::pre,post,?_⟩
      intro x
      rw [List.ofFn_succ]
      simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      change a 0 :: List.ofFn (fun n : Fin k => Function.update a j.succ x n.succ) =
        a 0 :: (pre++x::post)
      congr 1
      rw [←h x]
      congr 1
      funext l
      by_cases hl : l=j
      · subst hl; simp
      · simp [Function.update_of_ne,hl]

def labelList {k : ℕ} (a : Fin k → Paper.Field) (f : Fin k→JointTest 1) : List Letter :=
  List.ofFn fun j=>⟨a j,f j⟩

theorem labelList_update {k : ℕ} (a : Fin k→Paper.Field) (f : Fin k→JointTest 1) (i : Fin k) :
    ∃ pre post : List Letter, ∀ x : JointTest 1, labelList a (Function.update f i x)=pre++⟨a i,x⟩::post := by
  obtain ⟨pre,post,h⟩ := ofFn_update_slot (fun j=>Letter.mk (a j) (f j)) i
  refine ⟨pre,post,?_⟩
  intro x
  unfold labelList
  rw [←h ⟨a i,x⟩]
  congr 1
  funext j
  by_cases hj : j=i
  · subst hj; simp
  · simp [Function.update_of_ne,hj]

/-- Actual profile multilinearity, packaged as Mathlib's MultilinearMap on
fixed length and label order, from the existing exact ProfileLinear law. -/
private abbrev defaultFinEq (k : ℕ) : DecidableEq (Fin k) := inferInstance

def physicalMulti (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ} (a : Fin k→Paper.Field) :
    MultilinearMap ℂ (fun _ : Fin k=>JointTest 1) ℂ where
  toFun f := F (labelList a f)
  map_update_add' := by
    intro inst f i x y
    have hi : inst = defaultFinEq k := Subsingleton.elim _ _
    subst inst
    obtain ⟨pre,post,h⟩ := labelList_update a f i
    rw [h,h,h]
    exact hF.add pre post (a i) x y
  map_update_smul' := by
    intro inst f i c x
    have hi : inst = defaultFinEq k := Subsingleton.elim _ _
    subst inst
    obtain ⟨pre,post,h⟩ := labelList_update a f i
    rw [h,h]
    exact hF.smul pre post (a i) c x

/-- Exact scaled coordinate equivalence of one actual point-word test with
four flat coordinates, consistent with the actual joint scaled flattening. -/
def pointWordCLE (s : ℝ) (hs : s≠0) : Configuration 1 ≃L[ℝ] (Fin 4→ℝ) :=
  oneCLE.trans (scaledPoint s hs)

def liftFlat (s : ℝ) (hs : s≠0) : FlatTest 4 →L[ℂ] JointTest 1 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (pointWordCLE s hs)

@[simp] theorem liftFlat_apply (s : ℝ) (hs : s≠0) (f : FlatTest 4) (x : Configuration 1) :
    liftFlat s hs f x=f (scaledPoint s hs (x 0)) := rfl

/-- The local physical coefficient family is evaluated on the exact flat
block profile, not on an approximated lattice readout or relabeled word. -/
def flatMulti (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ} (a : Fin k→Paper.Field)
    (s : ℝ) (hs : s≠0) : MultilinearMap ℂ (fun _ : Fin k=>FlatTest 4) ℂ :=
  (physicalMulti F hF a).compLinearMap (fun _ => (liftFlat s hs).toLinearMap)

@[simp] theorem flatMulti_apply (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ} (a : Fin k→Paper.Field)
    (s : ℝ) (hs : s≠0) (f : Fin k→FlatTest 4) :
    flatMulti F hF a s hs f = F (labelList a (fun j=>liftFlat s hs (f j))) := rfl

/-- The exact scale sends the larger unit cell to a genuine compact set of
one-position physical test configurations. -/
def physicalOuter (s : ℝ) (hs : s≠0) : Set (Configuration 1) :=
  pointWordCLE s hs ⁻¹' closedCube 4 (origin 4)

theorem physicalOuter_compact (s : ℝ) (hs : s≠0) : IsCompact (physicalOuter s hs) :=
  (pointWordCLE s hs).toHomeomorph.isCompact_preimage.mpr (compact_closedCube (origin 4))

theorem liftFlat_support (s : ℝ) (hs : s≠0) (f : FlatTest 4)
    (hf : tsupport f ⊆ closedCube 4 (origin 4)) :
    tsupport (liftFlat s hs f) ⊆ physicalOuter s hs :=
  (tsupport_comp_subset_preimage f (pointWordCLE s hs).continuous).trans (preimage_mono hf)

/-- Physical derivative operator norm under the exact linear scale is bounded
by the flat one-position jet with its explicit finite-order scale factor. -/
theorem liftFlat_jet (s : ℝ) (hs : s≠0) (m : ℕ) (f : FlatTest 4) :
    jet m (liftFlat s hs f) ≤ max 1 ‖(pointWordCLE s hs).toContinuousLinearMap‖^m * jetMax 4 m f := by
  apply Seminorm.finset_sup_apply_le (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro n hn
  apply SchwartzMap.seminorm_le_bound ℂ 0 n _ (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro x
  rw [pow_zero,one_mul]
  let L := (pointWordCLE s hs).toContinuousLinearMap
  change ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ (max 1 ‖L‖)^m * jetMax 4 m f
  rw [L.iteratedFDeriv_comp_right (f.smooth n) x le_rfl]
  have hnm : n≤m := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (⇑f) (L x)‖ * ∏ _ : Fin n, ‖L‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ n (⇑f) (L x)‖ * ‖L‖^n := by simp
    _ ≤ jetMax 4 m f * (max 1 ‖L‖)^m := by
      apply mul_le_mul (jetMax_deriv hnm f (L x)) _ (by positivity) (apply_nonneg _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hnm)
    _ = _ := by ring

/-- A genuine fixed-label, compact local source bound gives the exact flat
unit-cell product bound needed by the constructed kernel. -/
theorem flatMulti_bound (F : Coeff Letter) (hF : ProfileLinear F) {k : ℕ} (a : Fin k→Paper.Field)
    (s : ℝ) (hs : s≠0) (m : ℕ) (C : ℝ) (hC : 0≤C)
    (hB : FixedWordBound F (List.ofFn a) (physicalOuter s hs) (jet m) C) :
    BoxProductBound (flatMulti F hF a s hs) m (C*(max 1 ‖(pointWordCLE s hs).toContinuousLinearMap‖^m)^k) := by
  classical
  intro f hf
  rw [flatMulti_apply]
  let w := labelList a (fun j=>liftFlat s hs (f j))
  have hl : w.map Letter.label=List.ofFn a := by simp [w,labelList]; rfl
  have hsupport : supported (physicalOuter s hs) w := by
    intro b hb
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hb
    rw [←hi]
    exact liftFlat_support s hs _ (hf i)
  have hh : ‖F w‖ ≤ C*prodJet (jet m) w := hB w hl hsupport
  calc
    _ ≤ C*prodJet (jet m) w := hh
    _ = C*∏j,jet m (liftFlat s hs (f j)) := by simp [w,prodJet,labelList,List.map_ofFn,List.prod_ofFn]
    _ ≤ C*∏j,(max 1 ‖(pointWordCLE s hs).toContinuousLinearMap‖^m)*jetMax 4 m (f j) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.prod_le_prod (fun _ _=>apply_nonneg _ _)
      intro j hj
      exact liftFlat_jet s hs m (f j)
    _ = _ := by simp [Finset.prod_mul_distrib,mul_assoc]

#print axioms physicalMulti
#print axioms flatMulti
#print axioms liftFlat_jet
#print axioms flatMulti_bound
end Step17Prep.JointRealization
