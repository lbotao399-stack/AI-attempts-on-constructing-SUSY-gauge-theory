import SeaHopping.Table

/-! A mass-independent lower bound at one lattice spacing. Bare profiles at distinct sites, all nine colour choices and a continuous one-entry probe share the same stage. No positive macroscopic separation is asserted. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (i l : Fin 4) (a b : Fin 3)

theorem constant_floor (n : ℕ) : 1/150 ≤ rate n / 24 := by
  unfold rate
  split <;> norm_num

include hs in
theorem continuous_link :
    ∃ (x : Site s.reference.geometry.n) (μ l : Fin 4),
      rate s.reference.geometry.n / 8 ≤ -(singlet s x μ l).re ∧
      (∀ g U, allHeights s x μ l (gauge g U) = allHeights s x μ l U) ∧
      ∀ a b : Fin 3,
        let f := readRow s (advance x μ,otherSpin μ l,b)
        let g := pairedFamily s (readRow s (x,l,a))
        let q := SeaEndpoint.probe (s:=s) (.edge x μ) a b
        Continuous f ∧ Continuous g ∧ Controlled s f 1 ∧ Controlled s g 1 ∧
        (∀ U k, f U k ≠ 0 → g U k = 0) ∧
        Continuous q ∧ (∀ P, ‖q P‖ ≤ 1) ∧
        best s f g (MeasurableSpace.comap Prod.snd inferInstance) = 0 ∧
        1/150 ≤ rate s.reference.geometry.n / 24 ∧
        rate s.reference.geometry.n / 24 ≤ ‖value s f g q‖ := by
  obtain ⟨x,μ,l,h⟩ := fix_link hs
  refine ⟨x,μ,l,h,invariant_source hs x μ l,fun a b =>
    ⟨continuous_const,(continuous_const (y:=partnerRow (unitRow (x,l,a)))),
      read_control _,paired_control (read_control _),?_,
      probe_cont _ _ _,probe_unit _ _ _,(raw_table hs x μ l a b).1,constant_floor _,
      coordinate_lower hs x μ l a b h⟩⟩
  intro U k hk
  have e : (advance x μ,otherSpin μ l,b) = k := by
    by_contra ne
    exact hk (by simp [readRow,unitRow,Matrix.one_apply,ne])
  subst k
  by_contra d
  exact edge_open s.reference.geometry.lower x μ
    (partner_support (x,l,a) (advance x μ,otherSpin μ l,b) d).1.symm

#print axioms XuGap.SeaHopping.constant_floor
#print axioms XuGap.SeaHopping.continuous_link

end XuGap.SeaHopping
