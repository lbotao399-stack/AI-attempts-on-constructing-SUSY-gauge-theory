import TrialShift.Diagonal

/-! Even one target cannot in general be required at a common cutoff. The separation is relative to nonemptiness of the family inputs. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift.Sparse

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

def CommonStart (F : CouplingFamily) (l K : ℕ) (C : ℝ) : Prop :=
  ∃ b, ∀ᶠ i in atTop, ∀ N ≥ b, TopEdge F l K C i N

theorem from_shift (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (h : CouplingShift F l K C) :
    CommonStart F l K C := by
  refine ⟨0,Eventually.of_forall fun i N _ => ?_⟩
  obtain ⟨y,hy,e⟩ := h (i*(l*K)) N (F.lo+4*C) ⟨by linarith,width⟩
  unfold TopEdge
  rw [Nat.succ_mul]
  exact ⟨y,⟨by linarith [hy.1],hy.2⟩,e⟩

theorem conflict (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (hd : 0 < l*K)
    (h : CommonStart F l K C) : ¬ CommonStart (family F K) l K C := by
  obtain ⟨b,p⟩ := h
  rintro ⟨c,q⟩
  obtain ⟨i,hp,hq,t⟩ := (p.and (q.and (eventually_ge_atTop (max b c)))).exists
  have s : max b c ≤ i*(l*K) := t.trans (Nat.le_mul_of_pos_right i hd)
  exact exclusive hc width hd i (hp _ ((le_max_left _ _).trans s))
    (hq _ ((le_max_right _ _).trans s))

/-- No existence of even the first physical input family is asserted. -/
theorem separation (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi) (h : LocalFive S l K C) :
    ∃ (G : CouplingFamily) (D : Disk G), G.lo = F.lo ∧ G.hi = F.hi ∧ D.R = S.R ∧
      Lattices G j l ∧ LocalFive D l K C ∧ ¬ CommonStart G l K C ∧ ¬ CouplingShift G l K C := by
  by_cases u : CommonStart F l K C
  · have a := conflict hc width (Nat.mul_pos lat.pos hK) u
    exact ⟨_,disk S K,rfl,rfl,rfl,lattice lat K,keep h,a,fun e =>
      a (from_shift hc width e)⟩
  · exact ⟨_,S,rfl,rfl,rfl,lat,h,u,fun e => u (from_shift hc width e)⟩

end TrialShift.Sparse

#print axioms TrialShift.Sparse.from_shift
#print axioms TrialShift.Sparse.conflict
#print axioms TrialShift.Sparse.separation
