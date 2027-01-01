import TargetBareSeeds.Cofinal

/-! Only limits of the bare seed polynomials enter the subsequence selection. Every higher reading is reconstructed on disjoint supports before asking for the physical limit data. -/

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
open TargetBareDifferences (Readings read_energy)
variable {φ ψ : ℕ → ℕ} {e : ℕ → ℝ}

def viewBare (κ : Bare →ₗ[ℂ] Y.R) (W : Word Y.R → ℂ) (w : Word Bare) : ℂ :=
  W (words (fun v => κ (code [] v)) w)

include h k in
theorem view_limit {S : ℕ → Word Y.R → ℂ} (s : Y.CutoffLimit c β φ S) :
    bareLimit p N c β (mixtures F) φ (fun m => viewBare κ (S m)) := by
  have f := restrict_limit h (seed_limit h k s)
  intro i w hw
  simpa only [viewBare,restrict,pull,words,List.map_map,Function.comp_def,embed_bare] using f i w hw

theorem view_period {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}
    (l : PeriodLimit ψ S W) :
    PeriodLimit ψ (fun i => viewBare κ (S i)) (viewBare κ W) :=
  fun _ hw => l _ ((disjoined _).mpr hw)

theorem restore_period (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hd : Tendsto p atTop atTop) (a : two p N c β Z (mixtures F))
    (hφ : StrictMono φ) (hψ : StrictMono ψ) {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}
    (s : Y.CutoffLimit c β φ S) (l : PeriodLimit ψ S W) :
    ∀ w, Disjoined w → fromBare h k (viewBare κ W) w = W w := by
  apply period_unique hd hψ (raise_period h k (view_period l)) l
  intro i w hw
  exact tendsto_nhds_unique (raise_bare h k hc hp hN a hφ (view_limit h k s) i w hw) (s i w hw)

def last (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ φ ψ T W, StrictMono φ → StrictMono ψ → bareLimit p N c β (mixtures F) φ T →
    PeriodLimit ψ T W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧
      (ℓ ≤ 0 → Nonempty (Readings Y (fromBare h k W)))

theorem last_iff (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hd : Tendsto p atTop atTop) (a : two p N c β Z (mixtures F)) :
    read_energy Y c β e ↔ last h k c β e := by
  constructor
  · intro E φ ψ T W hφ hψ hT hW
    exact E φ ψ _ _ hφ hψ (raise_bare h k hc hp hN a hφ hT) (raise_period h k hW)
  · intro E φ ψ S W hφ hψ s l
    obtain ⟨ℓ,t,ht,lim,A⟩ := E φ ψ _ _ hφ hψ (view_limit h k s) (view_period l)
    exact ⟨ℓ,t,ht,lim,fun hℓ => (A hℓ).map (changeReadings
      (restore_period h k hc hp hN hd a hφ hψ s l))⟩

end
end TargetBareSeeds

#print axioms TargetBareSeeds.viewBare
#print axioms TargetBareSeeds.view_limit
#print axioms TargetBareSeeds.view_period
#print axioms TargetBareSeeds.restore_period
#print axioms TargetBareSeeds.last
#print axioms TargetBareSeeds.last_iff
