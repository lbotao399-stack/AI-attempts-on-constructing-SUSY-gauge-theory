import NativeStages.Readings

/-! Calibration uses a common positive lower bound and the same two readings at the same period and cutoff. Transfer the two nested frequency tests without changing the probe. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}
open ChiralAlignment

theorem flux_again (p : Tendsto m atTop atTop) (s : Selection (program P m p).R)
    (w : Probe) (n : Names) (v : Label) :
    Later (w.flux n (P := program P m p) s v) (w.flux n (P := P) (old P p s) v) := by
  have a : ∀ᶠ i in atTop, ∀ μ, ∀ N,
      corrA (program P m p).R (s.p i) (s.c N) (w.word n v μ) =
      corrA P.R (s.p i) (s.c N) (w.word n v μ) :=
    eventually_all.mpr fun μ => on_A (P := P) (p := p) s strictMono_id id (w.word n v μ)
  filter_upwards [a] with i e
  intro N
  exact Finset.sum_congr rfl fun μ _ => e μ N

theorem calibrated (p : Tendsto m atTop atTop) (s : Selection (program P m p).R)
    (a : Calibrated names (P := P) (old P p s)) :
    Calibrated names (P := program P m p) s := by
  intro ε h
  obtain ⟨w,c,b,k⟩ := a ε h
  refine ⟨w,c,b,?_⟩
  have t := (flux_again p s w names names.φ).and (flux_again p s w names names.φb)
  apply (k.and_eventually t).mono
  rintro i ⟨f,x,y⟩
  exact f.mono fun N z => by rw [x N,y N]; exact z

theorem measured (p : Tendsto m atTop atTop) (a : ChiralAlignment.Input P names) :
    ChiralAlignment.Input (program P m p) names := by
  intro s z
  obtain ⟨b,k,e⟩ := a (old P p s) z
  exact ⟨b,calibrated (P := P) p s k,e⟩

end NativeStages

#print axioms NativeStages.flux_again
#print axioms NativeStages.calibrated
#print axioms NativeStages.measured
