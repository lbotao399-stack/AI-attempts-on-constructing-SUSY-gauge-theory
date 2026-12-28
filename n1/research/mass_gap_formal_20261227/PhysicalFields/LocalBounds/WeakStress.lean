import LocalBounds.StressStable
import LocalBounds.WordDetect
/-! A weak large-radius charge law on pairs of vacuum words recovers the
ordinary stress Ward identity for each local generator, on all of D. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {φ : Fields m hookTests Λ} {C : Currents φ} {A B : Ops D}
    {r : ℝ}

def Compose.weakStress (C : Currents φ) (g : Generators m) : Prop :=
  ∀ j a f u v, Tendsto
    (fun R : ℝ => wordPair φ (Hook.bracket (φ.generator a f) (stressCut C R j)) u v)
    atTop (𝓝 (wordPair φ (Hook.bracket (φ.generator a f) (g.π j)) u v))

theorem Compose.stress_exact (cyclic : φ.HilbertCyclic) (cons : Hook.Conserved C.T)
    (ward : weakStress C g) (hr : 0 < r) (j : Fin 4) (a : Λ) (k : hookTests.compact)
    (hk : tsupport (hookTests.val k) ⊆ box (r/4)) :
    Hook.bracket (φ.generator a k) (C.T j 0 (Hook.χ r * wardTest r hr)) =
      Hook.bracket (φ.generator a k) (g.π j) := by
  have ha : φ.generator a k ∈ φ.localAlgebra (box (r/4)) :=
    Algebra.subset_adjoin (show φ.generator a k ∈ φ.generators (box (r/4)) from ⟨a,k,hk,rfl⟩)
  apply word_operator_ext cyclic
  intro u v
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (ward j a k u v)
  filter_upwards [stress_stable cons hr ha] with R h
  rw [h j]

theorem Compose.stress_from_words (cyclic : φ.HilbertCyclic) (cons : Hook.Conserved C.T)
    (ward : weakStress C g) : C.StressLaw := by
  intro r hr
  refine ⟨⟨wardTime r hr,(wardBump r hr).contDiff_normed,ward_support hr le_rfl,
    (wardBump r hr).integral_normed,wardTest r hr,fun _ => rfl,ward_compact hr le_rfl,?_⟩⟩
  intro j a k hk
  have e := φ.translates g j a (f:=k.val) k.property
  rw [φ.read_eq a k.property] at e
  exact (congrArg (fun A : Ops D => Complex.I • A)
    (stress_exact cyclic cons ward hr j a k hk)).trans e

theorem Compose.stress_weak_iff (cyclic : φ.HilbertCyclic) (cons : Hook.Conserved C.T) :
    weakStress C g ↔ C.StressLaw := by
  refine ⟨stress_from_words cyclic cons,?_⟩
  intro ward j a k u v
  obtain ⟨r,ordinary⟩ := Currents.word_ordinary g ward [(a,k)]
  have he : φ.word [(a,k)] = φ.generator a k := by simp [Fields.word]
  rw [he] at ordinary
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (2*r),eventually_ge_atTop (1:ℝ)] with R hR h1
  have h : Hook.bracket (φ.generator a k) (stressCut C R j) =
      Hook.bracket (φ.generator a k) (g.π j) :=
    (Currents.toWord cons ordinary).translate R (zero_lt_one.trans_le h1) hR
      (wardTime 1 one_pos) (wardBump 1 one_pos).contDiff_normed (ward_support one_pos h1)
      (wardBump 1 one_pos).integral_normed (wardTest 1 one_pos) (fun _ => rfl) j
  rw [h]

#print axioms XuGap.Compose.stress_exact
#print axioms XuGap.Compose.stress_from_words
#print axioms XuGap.Compose.stress_weak_iff
end XuGap
