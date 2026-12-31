import JetProbe

/-! Replace arbitrary complex wave tests by the physical positive-energy
old time-axis3 chart in the original native free-jet separation proof.
Source-only port into pinned Lean 4.19 dependencies. The one remaining
polynomial premise is exactly the signed conjugate-chart lemma. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def physicalPoint (z : Fin 2 → ℂ) : Point :=
  Sum.elim z (fun i => if i = 0 then conj (z 1) else -conj (z 0))

abbrev PhysicalWave := (Fin 2 → ℂ) × Fin 3 × Bool

def physicalRead (w : PhysicalWave) : Module.Dual ℂ Lett :=
  readWave (physicalPoint w.1,w.2.1,w.2.2)

def PhysicalPolynomialDetection : Prop :=
  ∀ P : Spin, (∀ z, spinEval (physicalPoint z) P = 0) → P = 0

theorem physical_wave_separates (detect : PhysicalPolynomialDetection)
    (x : Lett) (h : ∀ w, physicalRead w x = 0) : x = 0 := by
  funext a
  apply Prod.ext
  · change (x a).1 = 0
    apply detect
    intro z
    exact h (z,a,false)
  · change (x a).2 = 0
    apply detect
    intro z
    exact h (z,a,true)

theorem physical_wave_span (detect : PhysicalPolynomialDetection)
    {ι : Type} [Fintype ι] (x : ι → Lett) (S : Submodule ℂ (ι → ℂ))
    (h : ∀ w, (fun i => physicalRead w (x i)) ∈ S)
    (f : Module.Dual ℂ Lett) : (fun i => f (x i)) ∈ S := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  have a : ∑ i, l (Pi.single i 1) • x i = 0 := by
    apply physical_wave_separates detect
    intro w
    rw [dual_sum]
    exact (Submodule.mem_dualAnnihilator _).mp hl _ (h w)
  rw [← dual_sum,a,map_zero]

theorem physical_on_samples (detect : PhysicalPolynomialDetection)
    (s : Finset Factor) (e : Bool) (S : Submodule ℂ (↥s → ℂ))
    (h : ∀ w r, (fun i : ↥s => if order i.val = r then
      physicalRead w (packet e i.val) else 0) ∈ S)
    (f : Module.Dual ℂ Lett) : (fun i : ↥s => f (packet e i.val)) ∈ S := by
  refine physical_wave_span detect (fun i : ↥s => packet e i.val) S (fun w => ?_) f
  have a := S.sum_mem (t := s.image order) (fun r _ => h w r)
  have b : (∑ r ∈ s.image order, fun i : ↥s =>
      if order i.val = r then physicalRead w (packet e i.val) else 0) =
      (fun i : ↥s => physicalRead w (packet e i.val)) := by
    funext i
    simp [Finset.sum_apply,Finset.mem_image_of_mem order i.property]
  rwa [b] at a

#print axioms LinearJets.physical_wave_separates
#print axioms LinearJets.physical_wave_span
#print axioms LinearJets.physical_on_samples
end LinearJets
