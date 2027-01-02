import ExactContacts.Inserted

/-! # Limits and null relations on the two original axes -/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag.Xi
namespace ExactContacts

variable {F G : ℕ → ℕ → ℂ}

theorem tiny_change (h : F =ᶠ[atTop] G) : Tiny F ↔ Tiny G := by
  unfold Tiny
  refine forall_congr' fun ε => forall_congr' fun _ => eventually_congr ?_
  exact h.mono fun i e => by rw [e]

theorem limit_change (h : F =ᶠ[atTop] G) (c : ℂ) : IterLim F c ↔ IterLim G c := by
  unfold IterLim
  exact exists_congr fun _ => and_congr_left fun _ =>
    eventually_congr (h.mono fun i e => by rw [e])

namespace Seed
variable {tr : Trajectory} (s : Seed tr) (l : Selection (ordinary s.ordered) → Mixture)
  (p : Profiles s.small) (r : ℕ) (k : Selection (ordinary s.ordered)) (q e : ℕ → ℕ)

def test0 (ω : Xi.Word (l k).T.L → ℂ) : Prop :=
  ∀ w : Xi.Word Label, SepA (Xi.tests w) → Tiny fun i N =>
    s.word0 l r (k.p (q i)) (k.c (e N)) w - ω (w.map fun u => ((l k).read u.1,u.2))

def testP (ν : Xi.Word (l k).T.L → ℂ) : Prop :=
  ∀ w : Xi.Word Label, SepP s.small.d (Xi.tests w) →
    IterLim (fun i N => s.wordP l r (k.p (q i)) (k.c (e N)) w)
      (ν (w.map fun u => ((l k).read u.1,u.2)))

theorem limit0_iff (ω : Xi.Word (l k).T.L → ℂ) :
    IsLimit0 (s.auxiliary l p) k q e ω ↔ s.test0 l r k q e ω := by
  unfold IsLimit0 test0
  simp only [s.corr_zero l p r]
  rfl

theorem grows (h : StrictMono q) :
    ∀ᶠ i in atTop, 2*s.small.d ≤ tr.side (k.p (q i)) :=
  (k.hp.comp h).tendsto_atTop.eventually (tr.side_lim.eventually_ge_atTop _)

theorem limitP_iff (h : StrictMono q) (ν : Xi.Word (l k).T.L → ℂ) :
    IsLimitP (s.auxiliary l p) k q e ν ↔ s.testP l r k q e ν := by
  refine forall_congr' fun w => forall_congr' fun a => limit_change ?_ _
  filter_upwards [s.grows k q h] with i hi
  exact funext fun N => s.corr_periodic l p r _ _ hi (fun f u => (a.1 f u).2)

theorem tinyP_iff (h : StrictMono q) (d : List (Label × List (Fin 4))) (w v : Xi.Word Label)
    (f : Test) (z : SepP s.small.d (Xi.tests w ++ f :: Xi.tests v)) :
    (Tiny fun i N => relationAt (s.auxiliary l p).corr d w v f (k.p (q i)) (k.c (e N))) ↔
    (Tiny fun i N => relationAt (s.wordP l r) d w v f (k.p (q i)) (k.c (e N))) := by
  apply tiny_change
  filter_upwards [s.grows k q h] with i hi
  exact funext fun N => congrFun (s.relation_periodic l p r d w v f z hi) _

end Seed
end ExactContacts
