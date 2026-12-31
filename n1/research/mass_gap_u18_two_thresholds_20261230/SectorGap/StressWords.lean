import SectorGap.MixedSquare
import SectorGap.DipolePrice
import SectorGap.WordCover

/-!
# Full selected tails for ordinary words

A limit on one further pair of cofinal maps fixes the value on
the original selection. The proof uses only the separated-word
comparison, with no Ward identity or energy hypothesis.
-/

noncomputable section
open scoped Topology
open Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi
namespace SectorGap.StressTest

variable {P : Programme} {E : Euclid P} {s : Selection P.R}
  {q e : ℕ → ℕ} {ω : Word (P.limit s).T.L → ℂ}

theorem full_tail (sw : LatticeDag.Xi.SeparatedWords P E)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) (hq : StrictMono q)
    (he : StrictMono e) (hω : IsLimitA s q e ω) {w : Word Label} (hw : SepA (tests w)) :
    Tendsto (fun z : Handoff.stage => corrA P.R (s.p z.1) (s.c z.2) w)
      Handoff.tails (𝓝 (ω (rd s w))) := by
  have d := OneMap.tiny_words sw s B hw
  have h : ω (rd s w) = omegaOf (kernelOf (E.G s) (P.limit s) B.onto) (rd s w) :=
    eq_of_tiny (hω w hw) (iterLim_const _) (d.sub hq he)
  rw [h, Metric.tendsto_nhds]
  intro ε hε
  apply Handoff.tails_iff.mpr
  simp only [dist_eq_norm]
  exact d ε hε

theorem arbitrarily {f : Handoff.stage → ℂ} {c : ℂ}
    (h : Tendsto f Handoff.tails (𝓝 c)) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, ∃ᶠ N in atTop, ‖f (i,N)‖ ≤ ε) ↔ c = 0 := by
  have t := Dipole.ceiling h.norm
  simpa only [Handoff.tails, frequently_curry_iff, norm_le_zero_iff] using t

theorem derivative {g : Test} {l : List Test} (h : SepA (g :: l)) (ν : Fin 4) :
    SepA (partialT ν g :: l) := by
  obtain ⟨c,d,e⟩ := WardLabels.sepA_cons.mp h
  exact WardLabels.sepA_cons.mpr ⟨partial_compact c,
    fun f hf => (d f hf).mono_left (partial_support ν g),e⟩

end SectorGap.StressTest

#print axioms SectorGap.StressTest.full_tail
#print axioms SectorGap.StressTest.arbitrarily
#print axioms SectorGap.StressTest.derivative
