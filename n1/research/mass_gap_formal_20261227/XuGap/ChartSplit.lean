import XuGap.ChartUnit

/-!
# The two-site condensate split on physical bands

The terms linear in the current stay at unit separation. Only the
remaining two products occur in the long-distance derivative.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {u z : WeylPair} {s a d b : V}

variable {c : ℝ} {v : ℂ} {p : Bool}

theorem MultipletChart.pair_center (h : x ≠ y) (k : SingleParity F p a)
    (hs : C.Centered s d v) (hc : 0 < c) :
    C.pair e h a s c = C.pair e h a d c + v • C.site e x a c ∧
      C.pair e h s a c = C.pair e h d a c + v • C.site e y a c := by
  obtain ⟨⟨hl,hu⟩,⟨hr,hw⟩⟩ := C.both_units e h k hc
  change pairSlice J e (C.site e x a) (J.atSite e y (J.unitSlice e)) c = _ at hu
  change pairSlice J e (J.atSite e x (J.unitSlice e)) (C.site e y a) c = _ at hw
  constructor
  · have t := ((C.pair_sum e h a s).congr (fun _ _ => rfl) (C.at_center e hs y)).2
    rw [((C.pair_sum e h a d).add_right (hl.scale_right v).1).2,(hl.scale_right v).2] at t
    have g := congrFun t c
    rw [Pi.add_apply,Pi.smul_apply,hu] at g
    exact g
  · have t := ((C.pair_sum e h s a).congr (C.at_center e hs x) (fun _ _ => rfl)).2
    rw [((C.pair_sum e h d a).add_left (hr.scale_left v).1).2,(hr.scale_left v).2] at t
    have g := congrFun t c
    rw [Pi.add_apply,Pi.smul_apply,hw] at g
    exact g

theorem MultipletChart.unit_site (x : Spatial) (a : V) (hc : 0 < c) :
    C.site physicalUnit x a c = Z.shell.shift c (spaceVector x) (C.full a c) := by
  rw [C.site_eq,JointSpectrum.atSite,C.shift hc.le,MultipletChart.scaledPoint]
  simp only [show (physicalUnit : ℝ) = 1 from rfl,inv_one,one_smul,mul_one]

theorem MultipletChart.unit_split (hx : x ≠ 0) (hs : C.Centered s d v) (u : WeylPair)
    (hc : 0 < c) :
    C.lineW x s (F.rayCurrent u) 1 c = C.lineW x d (F.rayCurrent u) 1 c +
      v • (Z.shell.orbit C.primary u c (spaceVector x) +
        Z.shell.orbit C.primary u c (-spaceVector x)) := by
  have ht := two_sites one_pos hx
  obtain ⟨h,g⟩ := C.pair_center physicalUnit ht (F.current_odd u) hs hc
  rw [C.lineW_eq ht,C.lineW_eq ht,h,g,C.unit_site _ _ hc,C.unit_site _ _ hc,C.ray_current]
  simp only [one_smul,map_neg,ShellTranslations.orbit,smul_add]
  abel

#print axioms XuGap.MultipletChart.pair_center
#print axioms XuGap.MultipletChart.unit_site
#print axioms XuGap.MultipletChart.unit_split

end XuGap
