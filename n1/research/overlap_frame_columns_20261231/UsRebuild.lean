import UsSelect

/-!
# Reconstructing every complex rotation from finitely many compact pairs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel
variable {T : Theory} {h : LabelRotations T} {N : ℕ} {F : Frame freeM T}

theorem sample_bound (h : LabelRotations T) (N : ℕ) [FiniteDimensional ℂ (T.dim N)]
    (E : T.dim N ≃ₗ[ℂ] freeM.X N) :
    (sample h N).card ≤ 2 * (freeM.d N)^2 := by
  have z := (Classical.choose_spec (sample_exists h N)).2
  change (sample h N).card ≤ finrank ℂ (ActionSpace T N) at z
  refine z.trans ?_
  unfold ActionSpace Module.End
  rw [Module.finrank_prod,Module.finrank_linearMap,Module.finrank_linearMap,E.finrank_eq]
  simp only [Free.X,finrank_euclideanSpace_fin]
  exact le_of_eq (by ring)

theorem reconstruct (s : Finset CompactPair) (a : Covers h N s)
    (r : ∀ k ∈ s, RotColumns h F N k.val) (g : GroupPair) : RotColumns h F N g := by
  intro j
  let x := basis (freeM.X N) j
  let test := fun p : ActionSpace T N =>
    Tendsto (fun i => F.J N i (p.1 ((F.J N i).symm x))) atTop (𝓝 (p.2 x))
  change test (together h N g)
  refine Submodule.span_induction (p := fun p _ => test p) ?_ ?_ ?_ ?_ (a g)
  · rintro _ ⟨k,hk,rfl⟩
    exact r k hk j
  · simp only [test,Prod.fst_zero,Prod.snd_zero,LinearMap.zero_apply,map_zero]
    exact tendsto_const_nhds
  · intro p q _ _ u v
    simp only [test,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add]
    exact Tendsto.add u v
  · intro c p _ u
    simp only [test,Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,map_smul]
    exact Tendsto.const_smul u c

def SampleTest (h : LabelRotations T) (F : Frame freeM T) (N : ℕ) : Prop :=
  ∀ k ∈ @sample T h N (Module.Finite.equiv (F.J N 0).symm), RotColumns h F N k.val

theorem recover_sample (r : SampleTest h F N) (g : GroupPair) : RotColumns h F N g := by
  letI : FiniteDimensional ℂ (T.dim N) := Module.Finite.equiv (F.J N 0).symm
  exact reconstruct (sample h N) (sample_covers h N) r g

#print axioms FrameRotation.sample_bound
#print axioms FrameRotation.reconstruct
#print axioms FrameRotation.SampleTest
#print axioms FrameRotation.recover_sample
end FrameRotation
