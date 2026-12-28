import XuGap.MultipletChart

/-!
# Both graded charge actions follow on every nonnegative band
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

variable (C : MultipletChart Z F) {e : ℝ}

theorem MultipletChart.readQ (f : SpaceTest) (i : Fin 2) (v : V) (p : Bool) :
    C.readTest (!p) f (F.Q i v) =
      Z.fields.susy.undotted i p (C.readTest p f v) := by
  simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
    F.hQ,Bool.not_not,map_add,map_smul]

theorem MultipletChart.readBar (f : SpaceTest) (i : Fin 2) (v : V) (p : Bool) :
    C.readTest (!p) f (F.bar i v) =
      Z.fields.susy.dotted i p (C.readTest p f v) := by
  simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
    F.hbar,Bool.not_not,map_add,map_smul]

def MultipletChart.actions (he : 0 ≤ e) : BandActions F Z.energy C.full e where
  part p := C.part p e
  split v := C.split v e
  Q i v p := (C.weak e (!p) (F.Q i v)).unique
    ((C.weak e p v).variation (Z.fields.susy.generatorQ Z.energy he i) p)
    (fun f _ => C.readQ f i v p)
  bar i v p := (C.weak e (!p) (F.bar i v)).unique
    ((C.weak e p v).variation (Z.fields.susy.generatorBar Z.energy he i) p)
    (fun f _ => C.readBar f i v p)

theorem MultipletChart.oddQ (he : 0 ≤ e) (i : Fin 2) {v : V}
    (h : ∀ f, F.smear f false v = 0) :
    C.full (F.Q i v) e = bandAct (Z.fields.susy.bandQ Z.energy i e) true (C.full v e) := by
  have b := C.absent h e
  have b' : C.part true e (F.Q i v) = 0 := by
    apply C.absent
    intro f
    rw [F.hQ,Bool.not_true,h,map_zero]
  rw [C.split,b',add_zero,C.split v,b,zero_add]
  exact (C.actions he).Q i v true

theorem MultipletChart.oddBar (he : 0 ≤ e) (i : Fin 2) {v : V}
    (h : ∀ f, F.smear f false v = 0) :
    C.full (F.bar i v) e = bandAct (Z.fields.susy.bandBar Z.energy i e) true (C.full v e) := by
  have b := C.absent h e
  have b' : C.part true e (F.bar i v) = 0 := by
    apply C.absent
    intro f
    rw [F.hbar,Bool.not_true,h,map_zero]
  rw [C.split,b',add_zero,C.split v,b,zero_add]
  exact (C.actions he).bar i v true

#print axioms XuGap.MultipletChart.readQ
#print axioms XuGap.MultipletChart.readBar
#print axioms XuGap.MultipletChart.oddQ
#print axioms XuGap.MultipletChart.oddBar

end XuGap
