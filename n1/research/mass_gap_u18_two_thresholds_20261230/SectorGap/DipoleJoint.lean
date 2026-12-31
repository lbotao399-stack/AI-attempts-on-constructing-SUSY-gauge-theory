import SectorGap.DipoleContinuity
import SectorGap.DipoleAlias
import SectorGap.DipoleTransfer

/-!
# A fixed finite panel for both input laws

Each reading uses one ordered pair of test functions and the
same period and cutoff for all terms. Positive ridge parameters
are removed last. A vanishing column requires no lower bound on
any finite-cutoff denominator.
-/

noncomputable section
open scoped Topology
open Filter GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.NameList
namespace SectorGap.Dipole

namespace Model

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (H : Model S G o M)
  {ι : Type} [Fintype ι]
include H

theorem real_last (u v : ι → Label) :
    Tendsto (realFit (kernel G o) u v) (𝓝 (0:ℝ)) (𝓝 (realFit (kernel G o) u v 0)) := by
  by_cases e : total (kernel G o) v = 0
  · have k : realFit (kernel G o) u v = fun _ => 0 := by
      funext δ
      rw [realFit,H.singular u v e,Complex.zero_re,zero_div]
    rw [k]; exact tendsto_const_nhds
  exact real_limit tendsto_const_nhds u v tendsto_id (by rwa [H.exact_weight])

theorem complex_last (u v : ι → Label) :
    Tendsto (complexFit (kernel G o) u v) (𝓝 (0:ℝ)) (𝓝 (complexFit (kernel G o) u v 0)) := by
  by_cases e : total (kernel G o) v = 0
  · have k : complexFit (kernel G o) u v = fun _ => 0 := by
      funext δ
      rw [complexFit,H.singular u v e,zero_div]
    rw [k]; exact tendsto_const_nhds
  exact complex_limit tendsto_const_nhds u v tendsto_id (by rwa [H.exact_weight])

theorem last (n : Names) :
    Tendsto (fun k => estimate o n (kernel G o) (Profiles.width k)) atTop
      (𝓝 (estimate o n (kernel G o) 0)) := by
  have a := (Complex.continuous_ofReal.tendsto _).comp
    (H.real_last (stressTarget n) (stressColumn o n))
  have b := H.complex_last (traceTarget n) (traceColumn n)
  have w : Tendsto Profiles.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact (tendsto_const_nhds.add (loss_limit tendsto_const_nhds _ _ (a.comp w))).add
    (loss_limit tendsto_const_nhds _ _ (b.comp w))

end Model

variable {tr : Trajectory} {R : Renormalization tr}

def stages : Filter (ℕ × Point.Stage) := atTop.curry Point.layers

theorem live : NeBot stages := by
  letI := cofinal
  rw [← frequently_true_iff_neBot,stages,frequently_curry_iff]
  exact (Eventually.of_forall fun _ => (frequently_true_iff_neBot Point.layers).mpr cofinal).frequently

def value (s : Selection R) (o : Ops) (n : Names) (j : ℕ × Point.Stage) : ℝ :=
  estimate o n (regulated s o j.2) (Profiles.width j.1)

def joint (s : Selection R) (o : Ops) (n : Names) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ j in stages, value s o n j ≤ ε

variable {s : Selection R} {o : Ops} {G : Points} {M : Mixture}

theorem convergence (H : Model s.S G o M) (n : Names) :
    Tendsto (value s o n) stages (𝓝 (estimate o n (kernel G o) 0)) := by
  have h := regulation (s := s) H.points
  have a (k : ℕ) : Tendsto (fun z => estimate o n (regulated s o z) (Profiles.width k))
      Point.layers (𝓝 (estimate o n (kernel G o) (Profiles.width k))) :=
    estimate_limit h o n (Profiles.width_pos k)
  exact Point.successive (f := value s o n) (m := Point.layers)
    (Eventually.of_forall a) (H.last n)

theorem joint_iff (H : Model s.S G o M) (n : Names) : joint s o n ↔ fits o n M := by
  letI := live
  exact (ceiling (convergence H n)).trans (H.exact_iff n)

theorem joint_eventual (H : Model s.S G o M) (n : Names) :
    joint s o n ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in stages, value s o n j ≤ ε := by
  letI := live
  have h := convergence H n
  exact ⟨fun j ε e => ((h.eventually_lt_const
    (lt_of_le_of_lt ((ceiling h).mp j) e))).mono fun _ t => t.le,
    fun j ε e => (j ε e).frequently⟩

variable {P : Programme} {E : Euclid P} {n : Names}

theorem joint_laws (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (named : Named P n) (d : Action.NameDims n) (fr : ChargeSquare.RotationComparison P) :
    CurrentSpinHalf P ∧ Action.HalfMultiplet P ↔
      ∀ s, EnergyZero (P.limit s).T → joint s (E.o s) n := by
  rw [both l c ch named d fr]
  exact forall_congr' fun s => forall_congr' fun _ =>
    (joint_iff (s := s) ⟨built l c ch s,l.points s,l.rot s,l.refl s,l.trans s⟩ n).symm

end SectorGap.Dipole

#print axioms SectorGap.Dipole.Model.real_last
#print axioms SectorGap.Dipole.Model.complex_last
#print axioms SectorGap.Dipole.Model.last
#print axioms SectorGap.Dipole.live
#print axioms SectorGap.Dipole.convergence
#print axioms SectorGap.Dipole.joint_iff
#print axioms SectorGap.Dipole.joint_eventual
#print axioms SectorGap.Dipole.joint_laws
