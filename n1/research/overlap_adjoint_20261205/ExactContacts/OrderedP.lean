import ExactContacts.Data
import ExactContacts.PeriodicSmear
import PeriodicTests.Readings

/-!
# The ordered words for both tori with one common scalar

The links of P and all their lifts remain arbitrary. The scalar
of every letter is computed on A at zero mass. The ordinary and
ordered products agree before evaluating either Grassmann integral.
-/

noncomputable section
open Filter GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Ordered
open LatticeGap.Xi LatticeDag.Xi XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Seed

variable {tr : Trajectory} (s : Seed tr) (l : Selection (ordinary s.ordered) → Mixture)
  (p : Profiles s.small) (r : ℕ) (i N : ℕ)

def fieldP (V : Label) (f : Test) (U : Config (s.small.lattice N).n) :=
  order (s.small.smear s.ordered0 i N V f U) -
    algebraMap ℂ _ ((s.fields l r).z0 i N V f)

def wordP (w : Xi.Word Label) : ℂ :=
  Magnetic.expect (tr.β i N) 0 fun U => (w.map fun u => s.fieldP l r i N u.1 u.2 U).prod

def word0 (w : Xi.Word Label) : ℂ :=
  wordO (atZero s.ordered0) (s.fields l r).z0 i N w

theorem field_periodic {V : Label} {f : Test} (h : 2*s.small.d ≤ tr.side i)
    (m : tsupport f ⊆ cube s.small.d) (U : Config (s.small.lattice N).n) :
    (s.auxiliary l p).field i N V f U = s.fieldP l r i N V f U :=
  s.small.centered s.ordered0 i N V f (s.notes r).z U (s.periodic0 i N V) h (fun _ t => m t)

theorem corr_periodic {w : Xi.Word Label} (h : 2*s.small.d ≤ tr.side i)
    (u : ∀ f ∈ Xi.tests w, tsupport f ⊆ cube s.small.d) :
    (s.auxiliary l p).corr i N w = s.wordP l r i N w := by
  refine congrArg (Magnetic.expect (tr.β i N) 0) (funext fun U => ?_)
  refine congrArg List.prod (List.map_congr_left fun v m => ?_)
  exact s.field_periodic l p r i N h (u v.2 (List.mem_map_of_mem m)) U

theorem corr_zero (w : Xi.Word Label) :
    corr0 (s.auxiliary l p) i N w = s.word0 l r i N w :=
  exact_ordinary (atZero s.ordered0) (s.notes r).z s.local0 i N w

theorem pointwise_iff :
    PeriodicTests.Pointwise (s.auxiliary l p) ↔
      ∀ w : Xi.Word Label, SepP s.small.d (Xi.tests w) → ∃ C : ℝ,
        ∀ᶠ j in atTop, ∀ᶠ k in atTop, ‖s.wordP l r j k w‖ ≤ C := by
  refine forall_congr' fun w => forall_congr' fun e => exists_congr fun C => eventually_congr ?_
  filter_upwards [tr.side_lim.eventually_ge_atTop (2*s.small.d)] with j h
  exact eventually_congr (.of_forall fun k => by
    rw [s.corr_periodic l p r j k h (fun f a => (e.1 f a).2)])

end ExactContacts.Seed
