import PressureWindow.Endpoint

/-! The limit area is attained by a measurable set of couplings. Neither measurability of the space of choices nor an interchange of the cutoff and period limits is required. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {Q : ℕ → ℝ → Prop} {zero : Bool}

theorem closed_area (g : ∀ b < η, RangeAt F C Q zero b) :
    RangeAt F C Q zero η := by
  obtain ⟨a,_,p,t⟩ := exists_seq_strictMono_tendsto η
  choose E m k q s using fun n => g (a n) (p n)
  have u : (⋃ n, E n) ⊆ window F C := iUnion_subset k
  have fin : volume (window F C) ≠ ⊤ := by rw [window, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  refine ⟨⋃ n, E n,MeasurableSet.iUnion m,u,?_,?_⟩
  · exact le_of_tendsto' t fun n =>
      (q n).trans (measureReal_mono (subset_iUnion E n) (measure_ne_top_of_subset u fin))
  intro x hx
  obtain ⟨i,v⟩ := mem_iUnion.mp hx
  exact s i x v

theorem almost (g : RangeAt F C Q zero (volume.real (window F C))) :
    ∀ᵐ x ∂volume.restrict (window F C), (∀ n, Q n x) ∧ Carries (F.tr x) zero := by
  obtain ⟨E,m,s,b,h⟩ := g
  let J := window F C
  have fin : volume J ≠ ⊤ := by unfold J; rw [window, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have z : volume (J \ E) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top_of_subset diff_subset fin)).mp
    rw [measureReal_diff s m fin]
    exact le_antisymm (sub_nonpos.mpr b) (sub_nonneg.mpr (measureReal_mono s fin))
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  apply ae_iff.mpr
  exact measure_mono_null (fun x y => by
    change ¬ (x ∈ J → _) at y
    exact ⟨(_root_.not_imp.mp y).1,fun e => y fun _ => h x e⟩) z

theorem exact_area (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (p : 0 < η)
    (size : PartitionSize S) (low : LateFloor S (l*K)) (shift : Narrow F l K C)
    (a : Test S (l*K) C η) (g : PressureFive S l K C → Covered S l K C Q zero) :
    RangeAt F C Q zero η := by
  obtain ⟨u,f⟩ := covers_of_test lat (Nat.mul_pos lat.pos hK) size hc width a
  have i : FiveAt S l K C u := ⟨size,comparison f p,low,shift,f.2.1⟩
  exact closed_area fun _ hb => (g ⟨u,i⟩).lower u i _ (f.2.2 _ hb)

end PressureWindow

#print axioms PressureWindow.closed_area
#print axioms PressureWindow.almost
#print axioms PressureWindow.exact_area
