import SectorGap.StressWeak
import SectorGap.ReverseRecover

/-!
# The same stress normalization on the lattice and in every limit

On separated words the one-sided test recovers each stress
identity. Conversely, for the full selected tails its error
converges to zero. The reversed pair estimate therefore pays
the all-length lattice test too.
-/

noncomputable section
open scoped Topology
open Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi LatticeDag.WardLabels
namespace SectorGap.StressTest

variable {P : Programme} {E : Euclid P} {n : Names}

theorem from_weak (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : LatticeDag.Xi.SeparatedWords P E) (named : Named P n)
    (w : ∀ s, EnergyZero (P.limit s).T → Weak s n) : StressWard P := by
  intro s onto en q e ω hq he hω ν V g F u a b d f
  obtain ⟨u,rfl⟩ := lift_word (s := s) onto u
  obtain ⟨V,rfl⟩ := onto V
  rw [tests_rd] at f
  have a' : SepA (g :: tests u) := by
    change SepA (g :: tests (rd s u)) at a
    rwa [tests_rd] at a
  have p : Ordered.Plateau g F (tests u) := ⟨a',b,d,f⟩
  have h := tail words (built l c ch s) (named s) hq he hω ν V g F u p
  have z := (arbitrarily h).mp (w s en ν V g F u p)
  have L := local_of_limit l c ch words s hq he hω
  exact (eq_neg_of_add_eq_zero_left z).trans
    (L.rules.der [] (rd s u) ((P.limit s).read V) ν g a).symm

theorem to_strong (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : LatticeDag.Xi.SeparatedWords P E) (named : Named P n) (w : StressWard P)
    (s : Selection P.R) (en : EnergyZero (P.limit s).T) : Strong s n := by
  intro ν V g F u p
  obtain ⟨q,e,ω,hq,he,hω,L⟩ := exists_local l c ch words s
  have B := built l c ch s
  have h := tail words B (named s) hq he hω ν V g F u p
  have a : SepA (g :: tests (rd s u)) := by rw [tests_rd]; exact p.sep
  have t := w s B.onto en q e ω hq he hω ν ((P.limit s).read V) g F (rd s u) a
    p.cpt p.one (by rw [tests_rd]; exact p.away)
  have d : ω (((P.limit s).T.der ν ((P.limit s).read V),g) :: rd s u) =
      -ω (((P.limit s).read V,partialT ν g) :: rd s u) :=
    L.rules.der [] (rd s u) _ ν g a
  rw [t,d,neg_add_cancel] at h
  exact h

theorem equivalent (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : LatticeDag.Xi.SeparatedWords P E) (named : Named P n) :
    StressWard P ↔ ∀ s, EnergyZero (P.limit s).T → Weak s n :=
  ⟨fun w s e => strong_weak (P := P) (to_strong l c ch words named w s e),
    from_weak l c ch words named⟩

theorem from_pairs (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : LatticeDag.Xi.SeparatedWords P E) (ward : EuclideanWard P)
    (mir : Action.MirrorNames P) (named : Named P n) (d : Action.NameDims n)
    (fr : ChargeSquare.RotationComparison P)
    (p : ∀ s, EnergyZero (P.limit s).T → ReverseWard.price s (E.o s) n) :
    ∀ s, EnergyZero (P.limit s).T → Strong s n :=
  to_strong l c ch words named (ReverseWard.recover l c ch words ward mir named d fr p).1

end SectorGap.StressTest

#print axioms SectorGap.StressTest.from_weak
#print axioms SectorGap.StressTest.to_strong
#print axioms SectorGap.StressTest.equivalent
#print axioms SectorGap.StressTest.from_pairs
