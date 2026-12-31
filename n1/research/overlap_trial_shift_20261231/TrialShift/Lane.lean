import TrialShift.Tail

/-! Shift the starting period and the common cutoff once. Require the incoming edge at every used successor. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

def lane (S : Disk F) (d K : ℕ) (C : ℝ) (a b : ℕ) : Model where
  R := S.R
  lo := F.lo
  hi := F.hi
  C₁ := C
  k := 1
  K := K
  V i := S.L ((a+i)*d)^4
  F i N := S.F ((a+i)*d) (b+N)
  FP i N := S.FP ((a+i)*d) (b+N)
  b i N := S.b ((a+i)*d) (b+N)
  q i N := ratio ((F.tr F.lo).size ((a+i)*d) (b+N))

def usable (S : Disk F) (d K : ℕ) (C : ℝ) (a b : ℕ) (A : ℝ) (i N : ℕ) : Prop :=
  Priced S d A (a+i) (b+N) ∧ ∀ j, i = j+1 → Edge F d K C (a+j) (b+N)

theorem usable_tail {d : ℕ} {A : ℝ} (ok : ∀ i, ∀ᶠ N in atTop, Priced S d A i N)
    (m : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Edge F d K C i N) :
    ∃ a b, (∀ N, usable S d K C a b A 0 N) ∧
      ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N := by
  obtain ⟨a,h⟩ := eventually_atTop.mp m
  obtain ⟨b,u⟩ := eventually_atTop.mp (ok (a+0))
  have t : Tendsto (fun N => b+N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_left N b) tendsto_id
  have base : ∀ N, usable S d K C a b A 0 N :=
    fun N => ⟨u _ (Nat.le_add_right _ _), fun j e => by omega⟩
  refine ⟨a,b,base,?_⟩
  rintro (_|i)
  · exact Eventually.of_forall base
  · filter_upwards [t.eventually (ok (a+(i+1))), t.eventually (h (a+i) (Nat.le_add_right _ _))]
      with N price step
    exact ⟨price, fun j e => by rw [Nat.succ.inj e] at step; exact step⟩

theorem lane_same (h : Lattices F j l) {a b : ℕ} (i N : ℕ) :
    (lane S (l*K) K C a b).q (i+1) N = (lane S (l*K) K C a b).q i (N+K) := by
  apply ratio_congr
  rw [← Nat.add_assoc, ← Nat.add_assoc b, Nat.succ_mul]
  exact sites h _ _

theorem lane_at {d a b : ℕ} {i : ℕ} {c : ℕ → ℕ} {x H r e : ℝ} (hx : x ∈ Ioo F.lo F.hi)
    (t : (lane S d K C a b).At x i c H r e) :
    LimitsAt S x ((a+i)*d) (fun n => b+c n) H r e :=
  Energy.model_at S (k := d) (K := K) (C₁ := C) hx ⟨t.pos,t.vacuum,t.ratio,t.energy⟩

end TrialShift

#print axioms TrialShift.usable_tail
#print axioms TrialShift.lane_same
#print axioms TrialShift.lane_at
