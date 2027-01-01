import TargetBareSeeds.Many
import TargetBareSeeds.Restore
import TargetLabelMotion.Separation

/-! The inner limit is a fixed finite sum on every separated tuple. Compact disjoint supports suffice when the periods tend to infinity. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
open TargetBareDifferences (Readings)
variable {φ ψ : ℕ → ℕ}

theorem inside.disjoint {V W : Type} {v : Word V} {w : Word W}
    (h : inside v w) (hw : Disjoined w) : Disjoined v := by
  induction h with
  | nil => exact ⟨by simp,.nil⟩
  | @cons a b l t h ht ih =>
    simp only [Disjoined,List.forall_mem_cons,List.pairwise_cons] at hw
    have tail := ih ⟨hw.1.2,hw.2.2⟩
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,tail.2⟩⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|hl
      · exact hw.1.1.of_isClosed_subset (isClosed_tsupport _) h
      · exact tail.1 e hl
    · intro e he
      obtain ⟨z,hz,hs⟩ := inside.origin ht e he
      exact (hw.2.1 z hz).mono h hs

def fromBare (T : Word Bare → ℂ) (w : Word Y.R) :=
  ((liftWord (terms h k) w).map fun v => T (words (erase h) v)).sum

theorem raise_bare (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : two p N c β Z (mixtures F)) (hφ : StrictMono φ) {T : ℕ → Word Bare → ℂ}
    (l : bareLimit p N c β (mixtures F) φ T) :
    Y.CutoffLimit c β φ (fun i => fromBare h k (T i)) := by
  have b := ((price_tests h hc hp).mp a).1
  have s := TargetBareDifferences.marked_probes h hc a.2
  obtain ⟨g,hg⟩ := section_exists h
  have e := recover_limit h hc s g hg hφ l
  rw [erase_factor h hg] at e
  exact raise_limit h k hc hp hN b hφ e

theorem raise_period {T : ℕ → Word Bare → ℂ} {W : Word Bare → ℂ}
    (l : PeriodLimit ψ T W) :
    PeriodLimit ψ (fun i => fromBare h k (T i)) (fromBare h k W) := by
  intro w hw
  exact sum_limit (liftWord (terms h k) w) (fun i u => T (ψ i) (words (erase h) u))
    (fun u => W (words (erase h) u))
    fun _ hu => l _ ((disjoined _).mpr ((lift_inside hu).disjoint hw))

theorem period_unique {A : Type} {T T' : ℕ → Word A → ℂ} {W W' : Word A → ℂ}
    (hd : Tendsto p atTop atTop) (hψ : StrictMono ψ)
    (l : PeriodLimit ψ T W) (l' : PeriodLimit ψ T' W')
    (same : ∀ m w, Separate (p m) w → T m w = T' m w)
    (w : Word A) (hw : Disjoined w) : W w = W' w := by
  refine tendsto_nhds_unique (l w hw) ((l' w hw).congr' ?_)
  exact (TargetLabelMotion.eventual_separation (hd.comp hψ.tendsto_atTop) hw).mono
    fun i hi => (same (ψ i) w hi).symm

def changeReadings {W W' : Word Y.R → ℂ} (eq : ∀ w, Disjoined w → W w = W' w)
    (A : Readings Y W) : Readings Y W' :=
  { A with limit := fun w hw => (A.limit w hw).trans (eq w hw) }

end
end TargetBareSeeds

#print axioms TargetBareSeeds.inside.disjoint
#print axioms TargetBareSeeds.fromBare
#print axioms TargetBareSeeds.raise_bare
#print axioms TargetBareSeeds.raise_period
#print axioms TargetBareSeeds.period_unique
#print axioms TargetBareSeeds.changeReadings
