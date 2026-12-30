import ActualRootTreeRead
import ActualHardTwoWeight

/-! Exact root-fixed constrained gauge Haar integral, preserving actual
mixed sources, including all zero cutoff/fermion fibers. Tree raw Haar
is integrated ONCE and its normalization is exactly one. -/
set_option maxHeartbeats 300000
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped BigOperators
variable (N : ℕ+)

/-- Root-fixed transformations preserve any scalar target plaquette
color, not just its gauge-invariant trace. The root frame there is 1. -/
theorem rootFrame_fieldStrength (T : TreeField N) (U : Paper.GaugeField (N*2))
    (x : Paper.Lattice N) (ρ σ : Fin 4) (a : Fin 3) :
    Paper.fieldStrength (Paper.gaugeTransform (treeFrame N T) U) x ρ σ a=
      Paper.fieldStrength U x ρ σ a := by
  unfold Paper.fieldStrength
  rw [Paper.plaquette_gauge,treeFrame_root]
  simp

theorem rootFrame_latticeField (T : TreeField N) (U : Paper.GaugeField (N*2))
    (x : Paper.Lattice N) (l : Paper.Field) :
    Paper.latticeField x (Paper.gaugeTransform (treeFrame N T) U) l=
      Paper.latticeField x U l := by
  cases l with
  | bilinear u=>rfl
  | strength ρ σ α=>simp [Paper.latticeField,rootFrame_fieldStrength]

theorem rootFrame_markGaugeFactor (T : TreeField N) (U : Paper.GaugeField (N*2))
    (m : RawPhysicalMark N) :
    markGaugeFactor N m (Paper.gaugeTransform (treeFrame N T) U)=markGaugeFactor N m U := by
  cases m with
  | bilinear x u=>rfl
  | strength x ρ σ α a=>exact rootFrame_fieldStrength N T U x ρ σ a

theorem rootFrame_jointGaugeWord (T : TreeField N) (U : Paper.GaugeField (N*2))
    (l : List (RawPhysicalMark N)) :
    jointGaugeWord N l (Paper.gaugeTransform (treeFrame N T) U)=jointGaugeWord N l U := by
  have e : (fun m : RawPhysicalMark N=>markGaugeFactor N m
      (Paper.gaugeTransform (treeFrame N T) U)) = (fun m=>markGaugeFactor N m U) :=
    funext (fun m=>rootFrame_markGaugeFactor N T U m)
  exact congrArg (fun f : RawPhysicalMark N→ℂ => (l.map f).prod) e

theorem rootFrame_rawPhysicalWord (T : TreeField N) (U : Paper.GaugeField (N*2))
    (l : List (RawPhysicalMark N)) :
    rawPhysicalWord N l (Paper.gaugeTransform (treeFrame N T) U)=rawPhysicalWord N l U := by
  have e : (fun m : RawPhysicalMark N=>markGaugeFactor N m
      (Paper.gaugeTransform (treeFrame N T) U) • markHeldSpin N m) =
      (fun m=>markGaugeFactor N m U • markHeldSpin N m) :=
    funext (fun m=>congrArg (fun z : ℂ=>z • markHeldSpin N m)
      (rootFrame_markGaugeFactor N T U m))
  exact congrArg (fun f : RawPhysicalMark N→Paper.Grassmann N => (l.map f).prod) e

/-- Normalization of the tree-fixed gauge density: exact equality to the
same actual undivided Wilson effective weight at EVERY V. -/
theorem actual_treeSlice_effectiveWeight (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) :
    (effectiveWeight N β c V:ℂ)=
      ∫ F,(Paper.wilsonWeight β c (treeSlice N F V):ℂ) ∂freeMeasure N := by
  rw [effectiveWeight,←integral_complex_ofReal]
  exact actual_treeSlice_read N V (fun U=>(Paper.wilsonWeight β c U:ℂ))
    (fun T U=>congrArg Complex.ofReal ((Paper.wilsonFamily N β hc).invariant (treeFrame N T) U))

/-- Literal joint marked coefficient, all fixed degrees, full fine
Wilson collar and correlated source before the free R integral. -/
theorem actual_treeSlice_jointCoefficient (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (V : Paper.GaugeField N) (l : List (RawPhysicalMark N)) :
    fineGaugeCoefficient N β c (jointGaugeWord N l) V =
      ∫ F,(Paper.wilsonWeight β c (treeSlice N F V):ℂ)*
        jointGaugeWord N l (treeSlice N F V) ∂freeMeasure N := by
  unfold fineGaugeCoefficient
  apply actual_treeSlice_read N V (fun U=>(Paper.wilsonWeight β c U:ℂ)*jointGaugeWord N l U)
  intro T U
  rw [rootFrame_jointGaugeWord]
  exact congrArg (fun y : ℝ => (y:ℂ)*jointGaugeWord N l U)
    ((Paper.wilsonFamily N β hc).invariant (treeFrame N T) U)

/-- Exact complete target fermionic integral after tree fixing, with every
literal tame source invariant under the root-fixed subgroup. No smoothness
assumption or division on boundary/singular fermion fibers. -/
theorem actual_treeSlice_integral (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (A : Paper.GaugeField (N*2)→Paper.Grassmann N) (hA : Paper.Tame A)
    (hInv : ∀ T U, A (Paper.gaugeTransform (treeFrame N T) U)=A U) :
    Paper.latticeIntegral β c A =
      ∫ V, ∫ F, (Paper.wilsonWeight β c (treeSlice N F V):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*A (treeSlice N F V))
          ∂freeMeasure N ∂Paper.gaugeMeasure N := by
  rw [actual_hardTwo_integral N β hc A hA]
  unfold hardTwoIntegral
  congr 1
  funext V
  unfold fiberIntegral fiberIntegrand
  apply actual_treeSlice_read N V (fun U=>(Paper.wilsonWeight β c U:ℂ)*Paper.berezin (Paper.gaussian (coarseKernel N V)*A U))
  intro T U
  rw [hInv]
  exact congrArg (fun y : ℝ => (y:ℂ)*Paper.berezin
      (Paper.gaussian (coarseKernel N V)*A U))
    ((Paper.wilsonFamily N β hc).invariant (treeFrame N T) U)

theorem actual_treeSlice_expectation (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (A : Paper.GaugeField (N*2)→Paper.Grassmann N) (hA : Paper.Tame A)
    (hInv : ∀ T U, A (Paper.gaugeTransform (treeFrame N T) U)=A U) :
    Paper.expectation β c A =
      (∫ V, ∫ F, (Paper.wilsonWeight β c (treeSlice N F V):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*A (treeSlice N F V))
          ∂freeMeasure N ∂Paper.gaugeMeasure N) /
      (∫ V, ∫ F, (Paper.wilsonWeight β c (treeSlice N F V):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*1)
          ∂freeMeasure N ∂Paper.gaugeMeasure N) := by
  unfold Paper.expectation
  rw [actual_treeSlice_integral N β hc A hA hInv,
    actual_treeSlice_integral N β hc (fun _=>1) (Paper.tame_const 1) (fun _ _=>rfl)]

theorem actual_treeSlice_vacuum_ne (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c) :
    (∫ V, ∫ F, (Paper.wilsonWeight β c (treeSlice N F V):ℂ)*
        Paper.berezin (Paper.gaussian (coarseKernel N V)*1)
          ∂freeMeasure N ∂Paper.gaugeMeasure N)≠0 := by
  rw [←actual_treeSlice_integral N β hc (fun _=>1) (Paper.tame_const 1) (fun _ _=>rfl),
    actual_hardTwo_integral N β hc (fun _=>1) (Paper.tame_const 1)]
  exact hardTwo_vacuum_ne N β hc

end
end Step17Source.Occupied.HardTwo
