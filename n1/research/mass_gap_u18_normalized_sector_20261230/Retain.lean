import PhysicalSector.Interval

/-! Restrict the family after the common cutoff has been chosen, before
energy and deficit selection. No change of the interval or of the integrals. -/
noncomputable section
open Filter Set MeasureTheory LatticeGap LatticeDag LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {p r : ℕ → ℕ}

def periods (fam : CouplingFamily) (hp : StrictMono p) : CouplingFamily where
  lo := fam.lo
  hi := fam.hi
  lt := fam.lt
  tr δ := (fam.tr δ).sub p id hp strictMono_id
  a_common := fam.a_common
  side_common x y := funext fun i => congrFun (fam.side_common x y) (p i)
  rate := by
    obtain ⟨c, hc, C, rate⟩ := fam.rate
    exact ⟨c, hc, C, fun i => rate (p i)⟩

def boxes (B : Boxes fam) (hp : StrictMono p) (hr : StrictMono r) : Boxes (periods fam hp) where
  c := B.c ∘ r
  mono := B.mono.comp hr
  e := B.e ∘ p
  u := B.u ∘ p
  ϰ := B.ϰ ∘ p
  H := B.H ∘ p
  w δ := B.w δ ∘ p

theorem retain {B : Boxes fam} (h : FamilyLeaves B) (hp : StrictMono p) (hr : StrictMono r) :
    FamilyLeaves (boxes B hp hr) := by
  obtain ⟨a, ha, b, rate⟩ := h.limits.rate
  obtain ⟨θ, hθ, C, hC, rare⟩ := h.deficits.rare
  refine ⟨⟨fun i => (h.limits.vacuum (p i)).mono fun _ t => t.comp hr.tendsto_atTop,
    fun i => (h.limits.ratio (p i)).mono fun _ t => t.comp hr.tendsto_atTop,
    fun i => (h.limits.energy (p i)).mono fun _ t => t.comp hr.tendsto_atTop,
    fun i => h.limits.integrable (p i), ⟨a, ha, b, fun i => rate (p i)⟩,
    fun i => h.limits.slope (p i)⟩, ⟨fun i => h.deficits.meas (p i),
    ⟨θ, hθ, C, hC, fun i => rare (p i)⟩, ?_⟩,
    fun K ε he => hp.tendsto_atTop.eventually (h.sign K ε he),
    fun ε he => hp.tendsto_atTop.eventually (h.volume ε he)⟩
  intro η hη
  obtain ⟨M, m⟩ := h.deficits.growth η hη
  exact ⟨M, fun i => m (p i)⟩

/-- The first two restrictions are independent of the real coupling.
The last period restriction q need not be. -/
theorem retain_choice {B : Boxes fam} (h : FamilyLeaves B) (hp : StrictMono p) (hr : StrictMono r) :
    ∀ᵐ δ ∂volume.restrict fam.I, δ ∈ fam.I ∧ ∃ (q : ℕ → ℕ) (hq : StrictMono q),
      Choice ((fam.tr δ).sub (p ∘ q) (B.c ∘ r) (hp.comp hq) (B.mono.comp hr)) ∧
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub (p ∘ q) (B.c ∘ r) (hp.comp hq) (B.mono.comp hr))
        (fun i N => B.w δ (p (q i)) (B.c (r N))) := by
  have m := choices (retain h hp hr) (S := fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  filter_upwards [m] with δ ⟨d, _, q, hq, e, v⟩
  exact ⟨d, q, hq, e, v⟩

#print axioms PhysicalSector.periods
#print axioms PhysicalSector.boxes
#print axioms PhysicalSector.retain
#print axioms PhysicalSector.retain_choice
end PhysicalSector
