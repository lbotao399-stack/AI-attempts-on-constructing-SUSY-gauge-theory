import PhysicalSector.JetSymbols
import PhysicalSector.MaxwellWave
import PhysicalSector.WeylWave
import PhysicalSector.FiniteSeparation

/-! Finite sampling of all spin polynomials at once. The independent
real and imaginary Maxwell potentials are both members of the original
real solution space. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

def maxwellRows (s : Finset Factor) (A : {A // Maxwell A}) (b : ↥s) : ℂ :=
  gaugeJet A.val b.val

def diracRows (s : Finset Factor) (u : {u // Weyl u}) (b : ↥s) : ℂ :=
  weylJet u.val b.val

set_option maxHeartbeats 600000 in
theorem sample_curvature (s : Finset Factor) (j : Fin 3 × Bool × SpinPoint) :
    (fun b : ↥s => componentAt j (gaugeSymbol b.val)) ∈
      Submodule.span ℂ (Set.range (maxwellRows s)) := by
  obtain ⟨a,q,x⟩ := j
  let p := momentum (spinAt x ∘ μ) (spinAt x ∘ μb)
  let F := if q then leftFlux (spinAt x ∘ μ) else rightFlux (spinAt x ∘ μb)
  have hf : Polarized p F := by
    unfold F
    split
    · exact polarized_left _ _
    · exact polarized_right _ _
  let n := s.sup fun b => b.1.weight
  obtain ⟨A,hA,ea⟩ := hf.real_jet n a Complex.reCLM
  obtain ⟨B,hB,eb⟩ := hf.real_jet n a Complex.imCLM
  let W := Submodule.span ℂ (Set.range (maxwellRows s))
  have e : (fun b : ↥s => componentAt (a,q,x) (gaugeSymbol b.val)) =
      maxwellRows s ⟨A,hA⟩ + Complex.I • maxwellRows s ⟨B,hB⟩ := by
    funext b
    obtain ⟨⟨l,b⟩,hb⟩ := b
    simp only [gaugeSymbol, component_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, maxwellRows]
    cases l with
    | gluino ds α => simp [gaugePair, gaugeJet]
    | curv ds i k =>
      have t : (Letter.curv ds i k).weight ≤ n :=
        Finset.le_sup (f := fun b : Factor => b.1.weight) hb
      have u : ds.length ≤ n := by simp only [Letter.weight] at t; omega
      rw [ea ds u, eb ds u]
      by_cases h : b = a
      · simp only [if_pos h]
        have c : ∀ z : ℂ, z = (Complex.reCLM z : ℂ) + Complex.I * (Complex.imCLM z : ℂ) :=
          fun z => by rw [mul_comm Complex.I]; exact (Complex.re_add_im z).symm
        rw [← c]
        cases q <;> simp [F, p, gaugePair, spin_leftFlux, spin_rightFlux, spin_word]
      simp [h]
  rw [e]
  exact W.add_mem (Submodule.subset_span (Set.mem_range_self _))
    (W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))

set_option maxHeartbeats 600000 in
theorem sample_gluino (s : Finset Factor) (j : Fin 3 × Bool × SpinPoint) :
    (fun b : ↥s => componentAt j (weylSymbol b.val)) ∈
      Submodule.span ℂ (Set.range (diracRows s)) := by
  obtain ⟨a,q,x⟩ := j
  let p := momentum (spinAt x ∘ μ) (spinAt x ∘ μb)
  let v := if q then leftSpin (spinAt x ∘ μ) else rightSpin (spinAt x ∘ μb)
  have e (α : Fin 4) :
      ∑ i, ∑ β, XuGap.ActualFiniteSU2OverlapU01.gammaSpin i α β * (v β * p i) = 0 := by
    unfold v
    split
    · exact dirac_left _ _ _
    · exact dirac_right _ _ _
  let n := s.sup fun b => b.1.weight
  obtain ⟨u,hu,eu⟩ := weyl_wave p v e n a
  refine Submodule.subset_span ⟨⟨u,hu⟩, ?_⟩
  funext b
  obtain ⟨⟨l,b⟩,hb⟩ := b
  simp only [weylSymbol, component_single, diracRows]
  cases l with
  | curv ds i k => simp [weylPair, weylJet]
  | gluino ds α =>
    have t : (Letter.gluino ds α).weight ≤ n :=
      Finset.le_sup (f := fun b : Factor => b.1.weight) hb
    have d : ds.length ≤ n := by simp only [Letter.weight] at t; omega
    rw [eu ds d]
    cases q <;> simp [v, p, weylPair, spin_leftSpin, spin_rightSpin, spin_word]

#print axioms PhysicalSector.maxwellRows
#print axioms PhysicalSector.diracRows
#print axioms PhysicalSector.sample_curvature
#print axioms PhysicalSector.sample_gluino
end PhysicalSector
