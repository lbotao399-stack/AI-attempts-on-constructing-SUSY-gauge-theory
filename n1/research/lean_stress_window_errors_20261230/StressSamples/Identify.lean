import StressSamples.Blocks

/-! Reconstruct a holomorphic kernel from normalized centers after finite robust averaging. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
abbrev Plan (k : ℕ) := ↥(centers k) → Schedule

def Matches (p : Plan k) (a : Data k) (F : Kernel k) : Prop :=
  DifferentiableOn ℂ F (tube k) ∧
  ∀ x : ↥(centers k), Tendsto (block (p x) x.val (a x)) atTop (𝓝 (F (euclid x.val)))

def resolve (p : Plan k) (a : Data k) : Kernel k := Classical.epsilon (Matches p a)

theorem exists_fit (p : Plan k) (a : Data k) {F : Kernel k}
    (h : Matches p a F) : Matches p a (resolve p a) :=
  Classical.epsilon_spec (show ∃ G, Matches p a G from ⟨F,h⟩)

theorem equal_of_centers {F G : Kernel k}
    (hf : DifferentiableOn ℂ F (tube k)) (hg : DifferentiableOn ℂ G (tube k))
    (e : ∀ x : ↥(centers k), F (euclid x.val) = G (euclid x.val)) : EqOn F G (tube k) := by
  have d : DifferentiableOn ℂ (fun z => F z - G z) (tube k) := hf.sub hg
  intro z hz
  apply sub_eq_zero.mp
  refine extend_tube d ?_ hz
  intro x hx
  obtain ⟨y,hy,ty⟩ := mem_closure_iff_seq_limit.mp ((centers_spec k).2.2 hx)
  have l : Tendsto (fun n => F (euclid (y n)) - G (euclid (y n))) atTop
      (𝓝 (F (euclid x) - G (euclid x))) := (value_cont d hx).tendsto.comp ty
  exact tendsto_nhds_unique l (tendsto_const_nhds.congr fun n => (sub_eq_zero.mpr (e ⟨y n,hy n⟩)).symm)

theorem matches_unique {p : Plan k} {a : Data k} {F G : Kernel k}
    (hf : Matches p a F) (hg : Matches p a G) : EqOn F G (tube k) :=
  equal_of_centers hf.1 hg.1 fun x => tendsto_nhds_unique (hf.2 x) (hg.2 x)

def Reliable (p : Plan k) (a b : Data k) : Prop := ∀ x, Stable k (p x) (a x) (b x)

theorem stable_eq {s : Schedule} {a b c : ℕ → ℂ} (h : Stable k s a b)
    (hc : ∀ᶠ m in atTop, c m = b m) : Stable k s a c := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hc
  intro δ hd L
  filter_upwards [h δ hd (max L M)] with n hn
  obtain ⟨G,hs,hg⟩ := hn
  refine ⟨G,hs,fun i hi => ?_⟩
  obtain ⟨hm,e⟩ := hg i hi
  rw [hM _ (le_of_max_le_right hm)]
  exact ⟨le_of_max_le_left hm,e⟩

theorem matches_of_fits {p : Plan k} {a b : Data k} {F : Kernel k}
    (h : Reliable p a b) (hb : Fits b F) : Matches p a F := by
  refine ⟨hb.1,fun x => kernel_limit _ hb.1 ((centers_spec k).1 x.property) ?_⟩
  exact stable_eq (h x) (hb.2 x)

theorem resolve_eq {p : Plan k} {a b : Data k} {F : Kernel k}
    (h : Reliable p a b) (hb : Fits b F) :
    EqOn (resolve p a) (recover b) (tube k) := by
  have r := matches_of_fits h (recover_fits hb)
  exact matches_unique (exists_fit p a r) r

def traceValue (p : Plan k) (a : Data k) (h : Fin k → Test) (ε : ℝ) :=
  ∫ x : Points k, resolve p a (shiftedPoint x ε) * ∏ j, h j (x j)

theorem trace_eq {p : Plan k} {a b : Data k} {F : Kernel k}
    (h : Reliable p a b) (hb : Fits b F) (g : Fin k → Test) {ε : ℝ} (he : 0 < ε) :
    traceValue p a g ε = boundary b g ε := by
  unfold traceValue boundary
  congr 1
  funext x
  rw [resolve_eq h hb (shifted_mem x he)]

#print axioms StressSamples.Plan
#print axioms StressSamples.Matches
#print axioms StressSamples.resolve
#print axioms StressSamples.exists_fit
#print axioms StressSamples.equal_of_centers
#print axioms StressSamples.matches_unique
#print axioms StressSamples.Reliable
#print axioms StressSamples.stable_eq
#print axioms StressSamples.matches_of_fits
#print axioms StressSamples.resolve_eq
#print axioms StressSamples.traceValue
#print axioms StressSamples.trace_eq

end StressSamples
