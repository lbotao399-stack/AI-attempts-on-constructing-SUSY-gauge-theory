import ChiralAlignment.Names
import ChiralAlignment.Limit

/-! The two interior coordinate errors refer to the same sequence of histories and a common scale. No fixed rate of volume growth relative to the observation level is imposed. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

variable {T : Theory} {F : Frame freeM T} {p m : T.dim 6}

open ChargedWave (Step)

/-- At level i take one simultaneous finite comparison. These are the
coordinates at the input and output of the charged block, with the part
outside the two columns included in the error. -/
def History (F : Frame freeM T) (p m : T.dim 6) : Prop :=
  ∃ (σ q N : ℕ → ℕ) (s : ℕ → ℕ → Step) (t : ℕ → ℂ) (b : ℕ → ℝ)
      (u v : ℕ → freeM.X 6),
    Tendsto σ atTop atTop ∧ Tendsto q atTop atTop ∧ Summable b ∧
    (∀ᶠ i in atTop, q i ≤ N i ∧ Allow (s i) b (q i) (N i)) ∧
    Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 y) ∧
    Tendsto (fun i => pairAt F p m (σ i) (t i) -
      intrinsic (s i) (q i) (N i) (u i) (v i)) atTop (𝓝 0)

theorem arrive (h : History F p m) : Arrival F p m := by
  obtain ⟨σ,q,N,s,t,b,u,v,ts,tq,hb,H,hu,hv,err⟩ := h
  have ok := H.mono fun _ hi => hi.2
  exact ⟨σ,t,ts,absorb (transported hb tq ok hu hv) err⟩

theorem orientation_of_history (h : History F p m) : Axis F p m :=
  of_window (test_arrival (arrive h))

theorem rank_of_history (h : History F p m) {a b : ℂ}
    (r : a • (p:T.L) + b • (m:T.L) = 0) : a = 0 ∧ b = 0 :=
  independent_names (arrive h) r

end ChiralAlignment

#print axioms ChiralAlignment.arrive
#print axioms ChiralAlignment.orientation_of_history
#print axioms ChiralAlignment.rank_of_history
