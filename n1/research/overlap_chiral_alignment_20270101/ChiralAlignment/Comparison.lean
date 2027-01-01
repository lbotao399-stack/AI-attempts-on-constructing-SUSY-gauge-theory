import ChiralAlignment.Registered
import ChiralAlignment.Phase
import ChiralAlignment.Identify

/-! Apply the finite comparison with every scale, period and terminal cutoff in its own place. The drift estimate is needed only at the observation level. -/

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
open ChargedWave (Step Chart Along)
namespace ChiralAlignment

variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P} {n : Names}
  {c d : ℂ} {s : Selection P.R} {l : Chart} {b : ℕ → ℝ} {C : ℝ}
  {T : Theory} {F : Frame freeM T} {p m : T.dim 6}

theorem passage (k : Bare P.R X n c d) (u : c ≠ 0) (v : d ≠ 0)
    (up : Tendsto l.tier atTop atTop) (hb : Summable b)
    (h : Cross X n c d l b C s F p m) : History F p m := by
  apply of_menu s.p s.c up hb
  intro δ pos
  exact ChargedWave.Along.mono (h _ (div_pos pos (Real.exp_pos C)))
    fun _ _ _ hi => transfer k u v pos hi

theorem orient (k : Bare P.R X n c d) (u : c ≠ 0) (v : d ≠ 0)
    (up : Tendsto l.tier atTop atTop) (hb : Summable b)
    (h : Cross X n c d l b C s F ((positive c)⁻¹ • p) ((negative c d)⁻¹ • m)) :
    Axis F p m ∧ ∀ a b : ℂ, a • (p:T.L) + b • (m:T.L) = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨f,g⟩ := scales u v
  have a := passage k u v up hb h
  exact ⟨phase f g (orientation_of_history a),fun _ _ => rank f g a⟩

/-- Specify one chart for all selections. Compare the two original names
in the units given by the finite raw calculation, before using chirality. -/
def Registered (X : LatticeGap.Xi.Auxiliary P) (n : Names) (c d : ℂ) (l : Chart)
    (b : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → LabelRotations (P.limit s).T →
  ∃ F : Frame freeM (P.limit s).T, F.Free3 ∧
    ∀ (p : (P.limit s).T.φ ∈ (P.limit s).T.dim 6)
      (m : (P.limit s).T.φb ∈ (P.limit s).T.dim 6),
      Cross X n c d l b C s F ((positive c)⁻¹ • ⟨_,p⟩) ((negative c d)⁻¹ • ⟨_,m⟩)

theorem register (k : Bare P.R X n c d) (u : c ≠ 0) (v : d ≠ 0)
    (up : Tendsto l.tier atTop atTop) (hb : Summable b)
    (h : Registered X n c d l b C) : Orientation P := by
  intro s e r
  obtain ⟨F,f,a⟩ := h s e r
  exact ⟨F,f,fun p m => (orient k u v up hb (a p m)).1⟩

/-- Both phases are fixed before the estimate and before the selection. -/
theorem at_zero {D : BoundsSplit.Notes P.tr} (r : OneMap.Renorm X D)
    (li : Construct.ListConditions n) (z : P.tr.Massless) :
    ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ Bare P.R X n c d ∧
      ∀ (l : Chart) (b : ℕ → ℝ) (C : ℝ), Tendsto l.tier atTop atTop → Summable b →
        Registered X n c d l b C → Orientation P := by
  obtain ⟨c,d,a,b,_,_,k⟩ := sources r li
  exact ⟨c,d,a,b,k z,fun _ _ _ up h => register (k z) a b up h⟩

end ChiralAlignment

#print axioms ChiralAlignment.passage
#print axioms ChiralAlignment.orient
#print axioms ChiralAlignment.register
#print axioms ChiralAlignment.at_zero
