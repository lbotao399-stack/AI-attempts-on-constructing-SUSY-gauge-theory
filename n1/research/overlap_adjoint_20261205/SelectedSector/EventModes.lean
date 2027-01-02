import SelectedSector.AxisModes

/-! Borel events of the full physical spectrum. The sets admitting
the bounded pointwise construction form a sigma algebra. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


theorem event_bound (A : Set FourMomentum) (p : FourMomentum) :
    ‖spectralEvent A p‖ ≤ 1 := by
  by_cases h : p ∈ A <;> simp [spectralEvent,h]

theorem event_empty : Modes (spectralEvent ∅) := by
  convert Modes.const 0 using 1
  funext p
  simp [spectralEvent]

theorem event_compl {A : Set FourMomentum} (h : Modes (spectralEvent A)) :
    Modes (spectralEvent Aᶜ) := by
  convert (Modes.const 1).sub h using 1
  funext p
  by_cases ha : p ∈ A <;> simp [spectralEvent,ha]

theorem event_union {A B : Set FourMomentum} (h : Modes (spectralEvent A))
    (k : Modes (spectralEvent B)) : Modes (spectralEvent (A ∪ B)) := by
  convert (h.add k).sub (h.mul k) using 1
  funext p
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;> simp [spectralEvent,ha,hb]

theorem event_iUnion (A : ℕ → Set FourMomentum) (h : ∀ i, Modes (spectralEvent (A i))) :
    Modes (spectralEvent (⋃ n, A n)) := by
  let B := fun n : ℕ => ⋃ i < n, A i
  have hb (n) : Modes (spectralEvent (B n)) := by
    induction n with
    | zero => simpa [B] using event_empty
    | succ n ih =>
      have he : B (n+1) = B n ∪ A n := by
        ext p
        simp only [B,mem_iUnion,mem_union]
        exact ⟨fun ⟨i,hi,ha⟩ => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)).elim
          (fun he => Or.inl ⟨i,he,ha⟩) (fun he => Or.inr (he ▸ ha)),
          fun hp => hp.elim (fun ⟨i,hi,ha⟩ => ⟨i,Nat.lt_succ_of_lt hi,ha⟩)
            (fun ha => ⟨n,Nat.lt_succ_self _,ha⟩)⟩
      rw [he]
      exact event_union ih (h n)
  refine Modes.limit 1 hb (fun n => event_bound _) (fun p => ?_)
  apply tendsto_const_nhds.congr'
  by_cases hp : p ∈ ⋃ n, A n
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    filter_upwards [eventually_gt_atTop i] with n hn
    have hm : p ∈ B n := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hn,hi⟩⟩
    simp [spectralEvent,hp,hm]
  filter_upwards with n
  have hm : p ∉ B n := by
    intro ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨_,hi⟩ := mem_iUnion.mp hi
    exact hp (mem_iUnion.mpr ⟨i,hi⟩)
  simp [spectralEvent,hp,hm]

def modeSpace : MeasurableSpace FourMomentum where
  MeasurableSet' A := Modes (spectralEvent A)
  measurableSet_empty := event_empty
  measurableSet_compl _ := event_compl
  measurableSet_iUnion := event_iUnion

#print axioms XuGap.SelectedSector.event_bound
#print axioms XuGap.SelectedSector.event_empty
#print axioms XuGap.SelectedSector.event_compl
#print axioms XuGap.SelectedSector.event_union
#print axioms XuGap.SelectedSector.event_iUnion
#print axioms XuGap.SelectedSector.modeSpace
end XuGap.SelectedSector
