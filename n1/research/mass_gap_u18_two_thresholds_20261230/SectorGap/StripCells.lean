import SectorGap.StripTransport
import SectorGap.Linked

/-!
# Stress and currents confined to a strip

There is no calibration at period zero. The first nonzero period
has side three. At all such periods the upper half of the coupling
interval needs no separate sign or growth measurement.
-/

noncomputable section
open Filter Set LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.BareRunning.Schedule
open ZeroGrid Calibrated

variable {s : Schedule} (L : Listing s.drive) {n₀ M : ℝ}

def Restricted (n₀ M : ℝ) (k : ℕ) (b : Cell) : Prop :=
  ∀ i, 0 < i → ∀ x ∈ Ioo s.family.lo s.family.hi, x ≤ s.cost →
    ∀ c : ℕ → ℕ, StrictMono c → ∀ D r, Reads L i x c D r →
      ∃ a m, CellAt s.family n₀ M k b i D a m ∧ StressAt s.family x i c r a m

def StripCells (n₀ M : ℝ) : Prop :=
  ∀ ε > 0, ∃ k b, Restricted L n₀ M k b ∧ (b.k.ν+1) * ChargeCalibration.volume n₀ k ≤ ε

theorem restrict (h : Thin L n₀ M) : StripCells L n₀ M := by
  intro ε he
  obtain ⟨k,b,t,u⟩ := h ε he
  exact ⟨k,b,fun i _ x hx _ => t i x hx,u⟩

/-- The one-box estimate from the actual readings at this location alone. -/
theorem price_at {k q : ℕ} {b : Cell} {η : ℝ}
    (hn : 0 < n₀) (t : Restricted L n₀ M k b) (ready : Ready b q)
    (v : (b.k.ν+1) * ChargeCalibration.volume n₀ k ≤ η*n₀^4)
    {i : ℕ} {x H e : ℝ} (h : Reached L i x H e) (p : 0 < i) (u : x ≤ s.cost) :
    |e| ≤ constant b q n₀ (max 0 M) η * Real.exp (η*H) := by
  obtain ⟨hx,c,hc,r,f⟩ := h
  have hh := shifted_nonneg hn (show 0/n₀^4 ≤ max 0 M by rw [zero_div]; exact le_max_left _ _)
    (deficit_floor (upper L) (Ioo_subset_Icc_self hx) f)
  obtain ⟨a,m,⟨E⟩,z⟩ := t i p x hx u c hc _ _ (from_limits hx f le_rfl).1
  obtain ⟨E'⟩ := shift_experiment (S := L.scalar.disk) (i := i) (k := k) (H := H)
    (M := M) hn (le_max_right 0 M) E
  obtain ⟨ha,he⟩ := cell_bound ready hh (le_max_left _ _) (volume_nonneg n₀ k) v E'
  rw [energy_eq (L.rate_iff.mp s.rate) hx f ha z,constant,mul_assoc,
    ← recover_exponent (max 0 M) H η hn]
  exact he

theorem short_growth (rel : L.Relative) (l : L.Small 1) (w : TwistBound L.scalar.disk)
    (hn : 0 < n₀) (t : StripCells L n₀ M) :
    Bands.Growth (Reached L) s.cost := by
  obtain ⟨A,hA⟩ := first_energy L rel l w
  intro η hp
  obtain ⟨k,b,u,v⟩ := t _ (mul_pos hp (pow_pos hn 4))
  obtain ⟨q,hq⟩ := cutoff_exists b
  let D := constant b q n₀ (max 0 M) η
  refine ⟨max A D,fun i x H e h loc => ?_⟩
  by_cases z : i = 0
  · subst i
    have cost := hA _ _ _ h
    obtain ⟨hx,c,hc,r,f⟩ := h
    have lo : 0 ≤ H := by simpa using deficit_floor (upper L) (Ioo_subset_Icc_self hx) f
    have big := Real.one_le_exp (mul_nonneg hp.le lo)
    exact (cost.trans (le_max_left A D)).trans
      (le_mul_of_one_le_right ((abs_nonneg _).trans (cost.trans (le_max_left A D))) big)
  exact (price_at L hn u hq v h (Nat.pos_of_ne_zero z) (loc.resolve_left z)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ D) (Real.exp_pos _).le)

theorem short_sign (hn : 0 < n₀) (t : LinkedOn L n₀ M (Iic s.cost)) :
    Bands.Sign (Reached L) s.cost := by
  intro K ε he
  filter_upwards [t.nonneg hn s.rate K ε he] with i b
  rintro x H e ⟨hx,c,hc,r,f⟩ u w
  exact b x hx u c hc H r e f w

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.restrict
#print axioms SectorGap.BareRunning.Schedule.price_at
#print axioms SectorGap.BareRunning.Schedule.short_growth
#print axioms SectorGap.BareRunning.Schedule.short_sign
