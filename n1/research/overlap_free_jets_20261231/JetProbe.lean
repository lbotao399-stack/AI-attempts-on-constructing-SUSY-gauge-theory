import WvSymbol

/-!
# Interpolation on finite sets of coloured letters by independent spinor evaluations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

abbrev Point := (Fin 2 ⊕ Fin 2) → ℂ
abbrev Wave := Point × Fin 3 × Bool

def spinEval (p : Point) : Spin →ₐ[ℂ] ℂ := MvPolynomial.aeval p

def chirality (d : Bool) : Weyl →ₗ[ℂ] Spin :=
  if d then LinearMap.snd ℂ _ _ else LinearMap.fst ℂ _ _

def readWave (w : Wave) : Module.Dual ℂ Lett :=
  ((spinEval w.1).toLinearMap.comp (chirality w.2.2)).comp (LinearMap.proj w.2.1)

theorem wave_separates (x : Lett) (h : ∀ w, readWave w x = 0) : x = 0 := by
  funext a
  apply Prod.ext
  · apply MvPolynomial.funext
    intro p
    simp only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,map_zero]
    exact h (p,a,false)
  · apply MvPolynomial.funext
    intro p
    simp only [Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,map_zero]
    exact h (p,a,true)

theorem dual_sum {ι U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup U] [Module ℂ U]
    (x : ι → U) (f : Module.Dual ℂ U) (l : Module.Dual ℂ (ι → ℂ)) :
    f (∑ i, l (Pi.single i 1) • x i) = l (fun i => f (x i)) := by
  rw [map_sum]
  have e (i) : f (l (Pi.single i 1) • x i) = l (Pi.single i (f (x i))) := by
    have eq : Pi.single i (f (x i)) = f (x i) • (Pi.single i 1 : ι → ℂ) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne h]
    rw [eq,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  simp_rw [e]
  rw [← map_sum,Finset.univ_sum_single]

theorem wave_span {ι : Type} [Fintype ι] (x : ι → Lett)
    (S : Submodule ℂ (ι → ℂ)) (h : ∀ w, (fun i => readWave w (x i)) ∈ S)
    (f : Module.Dual ℂ Lett) : (fun i => f (x i)) ∈ S := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  have a : ∑ i, l (Pi.single i 1) • x i = 0 := by
    apply wave_separates
    intro w
    rw [dual_sum]
    exact (Submodule.mem_dualAnnihilator _).mp hl _ (h w)
  rw [← dual_sum,a,map_zero]

def order : Factor → ℕ
  | (.curv ds _ _,_) | (.gluino ds _,_) => ds.length

def packet (e : Bool) : Factor → Lett
  | (.curv ds ρ σ,a) => if e then embedColour a (multiply (moment ds) (curvatureSymbol ρ σ)) else 0
  | (.gluino ds α,a) => if e then 0 else embedColour a (multiply (moment ds) (spinor α))

theorem on_samples (s : Finset Factor) (e : Bool) (S : Submodule ℂ (↥s → ℂ))
    (h : ∀ w r, (fun i : ↥s => if order i.val = r then readWave w (packet e i.val) else 0) ∈ S)
    (f : Module.Dual ℂ Lett) : (fun i : ↥s => f (packet e i.val)) ∈ S := by
  refine wave_span (fun i : ↥s => packet e i.val) S (fun w => ?_) f
  have a := S.sum_mem (t := s.image order) (fun r _ => h w r)
  have b : (∑ r ∈ s.image order, fun i : ↥s =>
      if order i.val = r then readWave w (packet e i.val) else 0) =
      (fun i : ↥s => readWave w (packet e i.val)) := by
    funext i
    simp [Finset.sum_apply,Finset.mem_image_of_mem order i.property]
  rwa [b] at a

#print axioms LinearJets.Point
#print axioms LinearJets.Wave
#print axioms LinearJets.spinEval
#print axioms LinearJets.chirality
#print axioms LinearJets.readWave
#print axioms LinearJets.wave_separates
#print axioms LinearJets.dual_sum
#print axioms LinearJets.wave_span
#print axioms LinearJets.order
#print axioms LinearJets.packet
#print axioms LinearJets.on_samples
end LinearJets
