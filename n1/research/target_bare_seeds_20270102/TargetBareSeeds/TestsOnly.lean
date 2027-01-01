import TargetBareSeeds.Transfer

/-! The original measurement requirements on the derivative family are equivalent to the seed tests and the readings evaluated on their explicit extension. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (Seeds family measured presented supplied)
open TargetBareClover (mixtures Wave waves)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Wave} {F : Seeds}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {X Y : RawArray p N (waves Z)} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
theorem same_data (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
    (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hd : Tendsto p atTop atTop) :
    measured p N c β e Z F Y ↔
      ProductBounds c p N β (waves Z) ∧ torus p N c β (waves Z) (mixtures F) ∧ last h k c β e := by
  have eq : measured p N c β e Z F Y ↔ ProductBounds c p N β (waves Z) ∧
      tests Y c β (family p N F) ∧ TargetBareDifferences.read_energy Y c β e := by
    simp only [measured,tests,and_assoc]
  rw [eq,transfer h k hc hp hN]
  exact and_congr Iff.rfl (and_congr_right fun b => last_iff h k hc hp hN hd b.1)

def required (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Z : ℕ → ℕ → Wave) (F : Seeds) : Prop :=
  ProductBounds c p N β (waves Z) ∧ torus p N c β (waves Z) (mixtures F) ∧
    ∀ (X : RawArray p N (waves Z)) ι (h : IsBare X (mixtures F) ι) κ
      (k : IsBare (presented p N Z F) (family p N F) κ), last h k c β e

theorem same_seed (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hd : Tendsto p atTop atTop) :
    required c p N β e Z F ↔ measured p N c β e Z F (presented p N Z F) := by
  obtain ⟨A,j,H⟩ := TargetBareClover.raw p N Z F
  obtain ⟨l,K⟩ := TargetBareDifferences.is_presented p N Z F
  have v := same_data (β := β) (e := e) H K hc hp hN hd
  constructor
  · rintro ⟨a,b,d⟩
    exact v.mpr ⟨a,b,d A j H l K⟩
  · intro z
    obtain ⟨a,b,_⟩ := v.mp z
    exact ⟨a,b,fun _ _ h _ k => ((same_data h k hc hp hN hd).mp z).2.2⟩

def sources (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) : Prop :=
  ∃ Z F, required c p N β e Z F

theorem equivalent (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hd : Tendsto p atTop atTop) :
    sources c p N β e ↔ supplied c p N β e :=
  exists_congr fun _ => exists_congr fun _ => same_seed hc hp hN hd

end
end TargetBareSeeds

#print axioms TargetBareSeeds.same_data
#print axioms TargetBareSeeds.required
#print axioms TargetBareSeeds.same_seed
#print axioms TargetBareSeeds.sources
#print axioms TargetBareSeeds.equivalent
