import ExactContacts.OrderedLimits

/-! # Exact forms of the two magnetic leaves on the selected word axes -/

noncomputable section
open Filter Function GoT LatticeGap LatticeGap.Xi LatticeDag.Xi
namespace ExactContacts.Seed
variable {tr : Trajectory} (s : Seed tr) (l : Selection (ordinary s.ordered) → Mixture)
  (p : Profiles s.small) (r : ℕ)

def common : Prop :=
  ∀ (k : Selection (ordinary s.ordered)) (q e : ℕ → ℕ) (ω ν : Xi.Word (l k).T.L → ℂ),
    EnergyZero (l k).T → Surjective (l k).read → StrictMono q → StrictMono e →
    s.test0 l r k q e ω → s.testP l r k q e ν →
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j) ∧ Tendsto a atTop (nhds 0) ∧
      CommonExpansion (l k).T s.small.d ω ν a

theorem common_iff : SameExpansion (s.auxiliary l p) ↔ s.common l r := by
  constructor
  · intro a k q e ω ν z v u w f g
    exact a k q e ω ν z v u w ((s.limit0_iff l p r k q e ω).mpr f)
      ((s.limitP_iff l p r k q e u ν).mpr g)
  intro a k q e ω ν z v u w f g
  exact a k q e ω ν z v u w ((s.limit0_iff l p r k q e ω).mp f)
    ((s.limitP_iff l p r k q e u ν).mp g)

def null : Prop :=
  ∀ (k : Selection (ordinary s.ordered)) (q e : ℕ → ℕ),
    EnergyZero (l k).T → StrictMono q → StrictMono e →
    Converges (s.auxiliary l p) k q e →
    ∀ d : List (Label × List (Fin 4)),
      (∀ (w v : Xi.Word Label) (f : Test), SepA (Xi.tests w ++ f :: Xi.tests v) →
        Tiny fun i N => relationAt (s.word0 l r) d w v f (k.p (q i)) (k.c (e N))) →
      ∀ (w v : Xi.Word Label) (f : Test), SepP s.small.d (Xi.tests w ++ f :: Xi.tests v) →
        Tiny fun i N => relationAt (s.wordP l r) d w v f (k.p (q i)) (k.c (e N))

theorem null_iff : Recon.NullOnP (s.auxiliary l p) ↔ s.null l p r := by
  constructor
  · intro a k q e z u v c d b w y f t
    apply (s.tinyP_iff l p r k q e u d w y f t).mp
    refine a k q e z u v c d (fun w' y' g h => ?_) w y f t
    have m := b w' y' g h
    rw [← s.relation_zero l p r] at m
    exact m
  intro a k q e z u v c d b w y f t
  apply (s.tinyP_iff l p r k q e u d w y f t).mpr
  refine a k q e z u v c d (fun w' y' g h => ?_) w y f t
  rw [← s.relation_zero l p r]
  exact b w' y' g h

end ExactContacts.Seed
