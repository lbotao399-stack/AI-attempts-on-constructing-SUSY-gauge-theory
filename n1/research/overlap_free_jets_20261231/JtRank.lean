import JtPath

/-!
# Leading-symbol rank is a lower bound on the rank of the actual free readings
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def descend (n : ℕ) : polyDim n →ₗ[ℂ] Label.dim n where
  toFun x :=
    have h : classicalZero.mkQ x.val ∈ labelsUpTo n := ⟨x.val,x.property,rfl⟩
    ⟨⟨classicalZero.mkQ x.val,le_iSup labelsUpTo n h⟩,h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def observed (n : ℕ) : Submodule ℂ (polyDim n) :=
  freeNull.comap ((Label.dim n).subtype.comp (descend n))

theorem observe (n : ℕ) (x : polyDim n) (h : x ∈ observed n)
    (Φ : Smooth) (a : Φ.Free) : Φ.value x.val = 0 := by
  change (descend n x).val ∈ freeNull at h
  exact (Submodule.mem_iInf _).mp h ⟨Φ,a⟩

def linearRead (n : ℕ) (j : ProbeSpace) (s : ℝ) : Module.Dual ℂ (polyDim n) :=
  j.2.comp ((path j.1.val s).toLinearMap.comp (polyDim n).subtype)

theorem leading_rank (n : ℕ) : finrank ℂ (observed n) ≤ finrank ℂ (symbolNull n) := by
  let s (q : ℕ) : ℝ := 1 / ((q : ℝ) + 1)
  have h (q) : s q ≠ 0 := by unfold s; positivity
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine rank_le (observed n) (symbolNull n) (fun q => shrink n (s q : ℂ)⁻¹)
    (fun q j => linearRead n j (s q)) (fun j => linearRead n j 0) ?_ ?_ ?_
  · intro q i x hx
    have ht := observe n _ hx (amp i.1.val (s q)) (amp_free _ _ i.1.property)
    change ((amp i.1.val (s q)).value.comp (dilate (s q : ℂ)⁻¹)) x.val = 0 at ht
    rw [path_ne_zero _ _ (h q)] at ht
    change i.2 (path i.1.val (s q) x.val) = 0
    rw [ht,map_zero]
  · intro i x
    exact (curve_test (path_mem i.1.val x.val) i.2).tendsto.comp hs
  · intro x hx
    refine (Submodule.mem_iInf _).mpr fun Φ => ?_
    change linValue Φ.val x.val = 0
    rw [← path_zero]
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l => hx ⟨Φ,l⟩

theorem tangent_bound (n : ℕ) :
    finrank ℂ (polyDim n ⧸ symbolNull n) + finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤
      finrank ℂ (Label.dim n) := by
  let N := freeNull.comap (Label.dim n).subtype
  let L := N.mkQ.comp (descend n)
  have k : LinearMap.ker L = observed n := by
    unfold L
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
    rfl
  have a := L.finrank_range_add_finrank_ker
  rw [k] at a
  have b := Submodule.finrank_le (LinearMap.range L)
  have c := N.finrank_quotient_add_finrank
  have d := (symbolNull n).finrank_quotient_add_finrank
  have e := leading_rank n
  have f : finrank ℂ N = finrank ℂ ↥(freeNull ⊓ Label.dim n) := finrank_comap_subtype _ _
  omega

#print axioms LinearJets.descend
#print axioms LinearJets.observed
#print axioms LinearJets.observe
#print axioms LinearJets.linearRead
#print axioms LinearJets.leading_rank
#print axioms LinearJets.tangent_bound
end LinearJets
