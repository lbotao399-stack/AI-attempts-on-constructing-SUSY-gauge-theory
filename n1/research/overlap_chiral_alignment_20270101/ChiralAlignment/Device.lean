import ChiralAlignment.Threshold

/-! Measurements for both names at the same indices. A witness for a positive lower bound is required only for its own fixed tolerance. -/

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

variable {P : Programme} {E : Euclid P} {s : Selection P.R} {n : Names}

/-- Directly in terms of the renormalized A words. -/
def Calibrated (n : Names) (s : Selection P.R) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : Probe, Sample (w.flux n s n.φ) (w.flux n s n.φb) ε

def One (n : Names) (s : Selection P.R) : Prop :=
  ∃ w : Probe, Fixed (w.flux n s n.φ) (w.flux n s n.φb)

theorem calibrate (h : One n s) : Calibrated n s := by
  obtain ⟨w,k⟩ := h
  exact fun _ p => ⟨w,sample k p⟩

/-- A simultaneous realization follows from the existing Ward and word inputs. -/
structure Device (n : Names) (s : Selection P.R) (ω : Word (P.limit s).T.L → ℂ) : Prop where
  onto : Surjective (P.limit s).read
  loc : Local (P.limit s).T ω
  pos : ∀ w : Probe, Tiny fun i N =>
    w.flux n s n.φ i N - w.read s ω ((P.limit s).T.δb 1 (P.limit s).T.φ)
  neg : ∀ w : Probe, Tiny fun i N =>
    w.flux n s n.φb i N - w.read s ω ((P.limit s).T.δb 1 (P.limit s).T.φb)

theorem device (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (words : SeparatedWords P E) (ward : EuclideanWard P) (s : Selection P.R)
    (e : EnergyZero (P.limit s).T) :
    ∃ ω, Device n s ω := by
  have B := built l Recon.closedLeaves ch s
  obtain ⟨q,b,ω,hq,hb,hw,L⟩ := exists_local l Recon.closedLeaves ch words s
  have d (w : Probe) := w.limit words B (named s) e hq hb hw ward
  refine ⟨ω,B.onto,L,fun w => ?_,fun w => ?_⟩
  · simpa only [(named s).φ] using d w n.φ
  · simpa only [(named s).φb] using d w n.φb

variable {ω : Word (P.limit s).T.L → ℂ}

theorem fixed_reading (d : Device n s ω)
    (p : (P.limit s).T.δb 1 (P.limit s).T.φ = 0)
    (m : (P.limit s).T.δb 1 (P.limit s).T.φb ≠ 0) : One n s := by
  obtain ⟨w,h⟩ := Probe.detect d.onto d.loc m
  refine ⟨w,?_,floor_of (d.neg w) h⟩
  simpa only [p,w.at_zero d.loc,sub_zero] using d.pos w

theorem no_slope (d : Device n s ω) (h : Calibrated n s) (z : ℂ) :
    (P.limit s).T.δb 1 (P.limit s).T.φb ≠ z • (P.limit s).T.δb 1 (P.limit s).T.φ := by
  intro eq
  obtain ⟨ε,hp,k⟩ := inverse_accuracy z
  obtain ⟨w,samp⟩ := h ε hp
  apply obstruction k _ samp
  have a := d.neg w
  simp only [eq,w.linear d.loc] at a
  have u := LatticeDag.Split.Tiny.smul (d.pos w) (-z)
  refine (LatticeDag.Split.Tiny.add a u).congr ?_
  intro i N
  ring

end ChiralAlignment

#print axioms ChiralAlignment.calibrate
#print axioms ChiralAlignment.device
#print axioms ChiralAlignment.fixed_reading
#print axioms ChiralAlignment.no_slope
