import NativeWindow.Magnetic
import NativeWindow.Flux
import NativeWindow.Ward
import NativeWindow.Rotation
import NativeWindow.Zero
import NativeWindow.Turn

/-! Install all direct readings with the original probes, vacuum scalar, and current labels on a single projected programme. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
open FieldNodes Construct Recon.Quarter Split

theorem direct {n : Names} (a : Rising 6 m) (r : Renorm X B)
    (q : QuarterConditions P.R n) (w : WardBesideHalf P o.R n)
    (b : ManyFieldsO (o.notes B)) (t : Energy.FluxFormulaHalf B n)
    (u : NullTwist.exteriorTest o.R0 B.G) (g : MagneticVacuum.Signal X)
    (v : PeriodicTests.Pointwise X) :
    Renorm (auxiliary X a.2.2) (notes B m) ∧
    QuarterConditions (program P m a.2.2).R n ∧
    WardBesideHalf (program P m a.2.2) (fields o a.2.2).R n ∧
    ManyFieldsO ((fields o a.2.2).notes (notes B m)) ∧
    Energy.FluxFormulaHalf (notes B m) n ∧
    NullTwist.exteriorTest (fields o a.2.2).R0 (notes B m).G ∧
    MagneticVacuum.Signal (auxiliary X a.2.2) ∧ PeriodicTests.Pointwise (auxiliary X a.2.2) :=
  by
    refine ⟨keep_renorm a r,quarters m q,ward (P := P) (R := o.R) a.2.2 w,?_,
      flux_formula (D := B) a.2.2 t,(turn (R := o.R0) a.2.2 B.G).mpr u,
      (signal X a.2.2).mpr g,(periodic X a.2.2).mpr v⟩
    rw [ordered_notes]
    exact many (D := o.notes B) a.2.2 b

theorem install (r : Renorm X B) (h : BoundedTests B o)
    (c : MassComparisonO o.R o.z (o.notes B)) :
    ∃ m, ∃ a : Rising 6 m, Renorm (auxiliary X a.2.2) (notes B m) ∧
      AtWindow B o a.2.2 ∧ MassComparisonO (fields o a.2.2).R (fields o a.2.2).z
        ((fields o a.2.2).notes (notes B m)) := by
  obtain ⟨m,a,v⟩ := (exact_test (respect r) 6).mp h
  refine ⟨m,a,keep_renorm a r,v,?_⟩
  rw [ordered_notes]
  exact compare (D := o.notes B) (R := o.R) (z := o.z) a.2.2 c

theorem install_zero (r : Renorm X B) (z : LatticeOpen.Massless P B o) (h : ZeroTests B o) :
    ∃ m, ∃ a : Rising 6 m, Renorm (auxiliary X a.2.2) (notes B m) ∧
      AtWindow B o a.2.2 ∧ LatticeOpen.Massless (program P m a.2.2) (notes B m) (fields o a.2.2) := by
  obtain ⟨m,a,v⟩ := (zero_exact (respect r) z 6).mp h
  exact ⟨m,a,keep_renorm a r,v,massless_data a.2.2 z⟩

end NativeWindow

#print axioms NativeWindow.direct
#print axioms NativeWindow.install
#print axioms NativeWindow.install_zero
