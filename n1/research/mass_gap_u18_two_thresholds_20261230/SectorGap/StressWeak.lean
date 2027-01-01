import SectorGap.StressWords

/-!
# Weak translations on the original separated lattice words

Four stresses against the differentiated cutoff and one insertion
against the differentiated field test. The sign follows from the
local derivative rule.
-/

noncomputable section
open scoped Topology
open Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi
namespace SectorGap.StressTest

variable {P : Programme} {E : Euclid P} {s : Selection P.R}
  {q e : ℕ → ℕ} {ω : Word (P.limit s).T.L → ℂ}
  {tr : Trajectory} {R : Renormalization tr} {n : Names}

def remainder (s : Selection R) (n : Names) (ν : Fin 4) (V : Label) (g F : Test)
    (l : Word Label) (z : Handoff.stage) : ℂ :=
  (∑ μ, corrA R (s.p z.1) (s.c z.2) ((n.Θ μ ν,partialT μ F) :: (V,g) :: l)) +
    corrA R (s.p z.1) (s.c z.2) ((V,partialT ν g) :: l)

def Weak (s : Selection R) (n : Names) : Prop :=
  ∀ ν V g F l, Ordered.Plateau g F (tests l) →
    ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, ∃ᶠ N in atTop, ‖remainder s n ν V g F l (i,N)‖ ≤ ε

def Strong (s : Selection R) (n : Names) : Prop :=
  ∀ ν V g F l, Ordered.Plateau g F (tests l) →
    Tendsto (remainder s n ν V g F l) Handoff.tails (𝓝 0)

theorem strong_weak (h : Strong s n) : Weak s n := fun ν V g F l p =>
  (arbitrarily (h ν V g F l p)).mpr rfl

theorem tail (sw : LatticeDag.Xi.SeparatedWords P E) (B : Built s.S (E.G s) (E.o s) (P.limit s))
    (h : HasNames n (P.limit s)) (hq : StrictMono q) (he : StrictMono e) (hω : IsLimitA s q e ω)
    (ν : Fin 4) (V : Label) (g F : Test) (l : Word Label) (p : Ordered.Plateau g F (tests l)) :
    Tendsto (remainder s n ν V g F l) Handoff.tails
      (𝓝 ((∑ μ, ω (((P.limit s).T.Θ μ ν,partialT μ F) ::
          ((P.limit s).read V,g) :: rd s l)) +
        ω (((P.limit s).read V,partialT ν g) :: rd s l))) := by
  unfold remainder
  refine Tendsto.add (tendsto_finset_sum _ fun μ _ => ?_) ?_
  · rw [← h.Θ μ ν]
    exact full_tail sw B hq he hω (w := (n.Θ μ ν,partialT μ F) :: (V,g) :: l)
      (RingSplit.sep_flux p.sep p.cpt p.one p.away μ)
  · exact full_tail sw B hq he hω (w := (V,partialT ν g) :: l) (derivative p.sep ν)

end SectorGap.StressTest

#print axioms SectorGap.StressTest.strong_weak
#print axioms SectorGap.StressTest.tail
