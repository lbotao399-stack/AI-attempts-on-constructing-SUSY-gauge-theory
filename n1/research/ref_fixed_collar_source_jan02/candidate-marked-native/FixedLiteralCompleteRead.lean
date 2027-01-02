import FixedLiteralMark
import LiteralPairedNativeRead
import ConstantMassOrientation
import NativeSoftFrame
import NativeMasslessPhase
import ActualMarkedReceiver
import PaperBareBridge
import WeightedRawReadReceiver
set_option autoImplicit false
noncomputable section
namespace Paper.FixedLiteralCompleteRead
open YM YM.CF YM.CF.Fock YM.CF.Scree YM.CF.Skye YM.CF.SU YM.CF.Tulip YM.CF.Dial
open YM.CF.Phase YM.CF.Cube YM.CF.Paige YM.CF.Lat YM.CF.Brace YM.CF.Spire YM.Lattice
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Matrix Complex MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra

/-- The actual literal fine-to-fermion exact source is applied before
the old translated index is compared with the native anticut. -/
lemma owner_linked {N : Side} (U : Bkg (More N)) :
    ownerPi N (fun i=>ofE (U i)) = positivePart (opposite N) (fun i=>ofE (links U i)) := by
  unfold ownerPi positivePart
  rw [hermitian_is]
  have hcut : targetCut N=opposite N := rfl
  have hh := Paper.links_is (N:=N) (fun i=>ofE (U i))
  have hfield : (fun i=>toE (ofE (U i)))=U := by funext i; rfl
  rw [hfield] at hh
  rw [hcut,←hh]

/-- Same physical guarded raw field, same fixed chosen literal
cutoff and coupling. The actual even period fixes the absolute
Berezin vacuum phase. All finite raw marks, with no physical
spectral gap and no new source normalization. -/
theorem actual_marked_read {m B L : Side} {j : ℕ} {ho : Odd L.val}
    {Y : Pricing j L ho (Thread j)} {e : ℝ}
    (P : Grasp Y B e) (size : P.roundZ≤(CSide m B).val)
    (hEven : Even (CSide m B).val) (hn : 1<(CSide m B).val)
    (β : ℝ) {c : SU2→ℝ} (hc : IsCutoff c)
    (U : Skin m B) (hU : Guard U e)
    (hw : wilsonWeight β c (fun i=>ofE (U i))≠0)
    (F : Grassmann (CSide m B)) :
    FixedLiteralMark.read (CSide m B) F (changeM P U babyM) =
      WeightedRawReadReceiver.bareRead (fun _=>F) (fun i=>ofE (U i)) := by
  let N := CSide m B
  let X : Sheen m B := fun _=>Classical.choice (inferInstance : Nonempty Cube.Ballot)
  let T := FixedLiteralMark.T N
  let J := FixedLiteralMark.J N
  let C := FixedLiteralMark.C N
  let P₀ := PhysicalPort.targetPort (ActualMarkedReceiver.literalPlus N)
  let P₁ := PhysicalPort.targetPort (ownerPi N (fun i=>ofE (U i)))
  have hdonor : C=postC X := FixedLiteralMark.donor_eq X
  have h₀ : twist T P₀=tickA N := ActualMarkedReceiver.actual_unit_plus N hn
  have h₁ : twist T P₁=spar j babyM U := by
    have hR := plaq_lens P.baseY hU
    have hT := ActualMarkedReceiver.literal_adjoint_band (links U) hR
    have h := NativeBorderRead.actual_projection (links U) hR hT
    have hp := Brace.frame_init P.topB P.baseY (P.couture size Brace.firstM) hU
    have hP : spar j babyM U=PhysicalPort.nativePort
        (projector (frame matter (links U) (anticut N)).H) := hp
    unfold P₁
    rw [owner_linked,hP]
    exact h
  have hbra : filled (tickA N) C=mateK N := by
    rw [hdonor]
    exact Dial.constB (hook X ∘ node) (fun _=>hookN ..)
  have hket : changeM P U babyM=filled (spar j babyM U) C := by
    rw [hdonor]
    exact YM.CF.Spire.ConstantAdjoint.physical_changeM_exact P size hU X
  obtain ⟨hJ,hr⟩ := LiteralPairedNativeRead.literal_all_native N hEven
    (ConstantMassOrientation.mass_orientation N hEven) β hc (fun i=>ofE (U i)) hw F
  rw [FixedLiteralMark.read_apply,←hbra,hket]
  rw [FixedLiteralMark.arbitrary_fock_transfer N P₀ P₁ _ _ h₀ h₁ F]
  rw [←hr]
  unfold WeightedRawReadReceiver.bareRead
  rfl

end Paper.FixedLiteralCompleteRead

namespace Paper.FixedLiteralCompleteRead
open YM YM.CF YM.CF.Fock YM.CF.Scree YM.CF.Skye YM.CF.SU YM.CF.Tulip YM.CF.Dial
open YM.CF.Phase YM.CF.Cube YM.CF.Paige YM.CF.Lat YM.CF.Brace YM.CF.Spire YM.Lattice
open YM.CF.Py.FixedCollar YM.CF.SplitFlag.SoftStart
open Matrix Complex MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
attribute [local instance] opCStarAlgebra

/-- The exact smooth fixed-collar physical weight and target Wilson
weight carry the specified global normalization. This is an identity
of scalar functions on the *same* raw fine lattice. -/
lemma physical_scalar {N : Side} (r β : ℝ) (y : Orbit N) :
    fixedWeight cutoffPlateau r β y.1 =
      (Real.exp (-β*(Fintype.card (YM.Lattice.Face (YM.Lattice.Per (More N))):ℝ)):ℂ) *
      wilsonWeight β (physicalCutoff r) (CityLiteralRead.literalize y) := by
  have hh := native_wilson_factor (More N) β r (CityLiteralRead.literalize y)
  have he : (fun i=>toE (CityLiteralRead.literalize y i))=y.1 := by funext i; rfl
  rw [he] at hh
  unfold fixedWeight fixedCutoff traceCollar
  exact_mod_cast hh

/-- Exact AE composition of the actual native selected density and
raw marked receiver. This version receives the relevant selected
start law and its actual Roof bound, keeping these source requirements
visible. It is not a claim that the latest hard-family score has
closed the physical fixed-collar gate. -/
lemma selected_marked_ae {m B L : Side} {j : ℕ} {ho : Odd L.val}
    {Y : Pricing j L ho (Thread j)} {e : ℝ}
    (P : Grasp Y B e) (size : P.roundZ≤(CSide m B).val)
    (hEven : Even (CSide m B).val) (hn : 1<(CSide m B).val)
    (r β : ℝ) (hr : 0<r) (hsmall : r≤1/1000)
    (F : GaugeField (CSide m B*2)→Grassmann (CSide m B))
    (start : Orbit (CSide m B)→Phys (CSide m B))
    (hstart : start =ᵐ[city (CSide m B)] fun y =>
      fixedWeight cutoffPlateau r β y.1 • changeM P y.1 babyM)
    (hroof : ∀ y : Orbit (CSide m B),fixedWeight cutoffPlateau r β y.1≠0→Guard y.1 e) :
    (fun y=>FixedLiteralMark.read (CSide m B) (F (CityLiteralRead.literalize y)) (start y))
      =ᵐ[city (CSide m B)] fun y=>
        (Real.exp (-β*(Fintype.card (YM.Lattice.Face (YM.Lattice.Per (More (CSide m B)))):ℝ)):ℂ)*
        LiteralRatioReceiver.weightedRead β (physicalCutoff r) F (CityLiteralRead.literalize y) /
        massIntegral (CSide m B) := by
  filter_upwards [hstart] with y hy
  let N:=CSide m B
  let a : ℂ := Real.exp (-β*(Fintype.card (YM.Lattice.Face (YM.Lattice.Per (More N))):ℝ))
  let U := CityLiteralRead.literalize y
  have hC : IsCutoff (physicalCutoff r) := physicalCutoff_valid hr hsmall
  have hscalar := physical_scalar r β y
  rw [hy,map_smul]
  by_cases hw : wilsonWeight β (physicalCutoff r) U=0
  · rw [hscalar,show wilsonWeight β (physicalCutoff r) (CityLiteralRead.literalize y)=0 from hw,
      mul_zero,zero_smul]
    simp [LiteralRatioReceiver.weightedRead,U,hw]
  · have hguard : Guard y.1 e := hroof y (by rw [hscalar]; exact mul_ne_zero (by exact_mod_cast Real.exp_ne_zero _) hw)
    have h := actual_marked_read P size hEven hn β hC y.1 hguard hw (F U)
    rw [hscalar,h]
    unfold WeightedRawReadReceiver.bareRead LiteralRatioReceiver.weightedRead
    simp only [smul_eq_mul]
    ring

/-- The exact integrated physical normalization for every admissible
literal marked read, including the full auxiliary repair/tag measure. -/
theorem selected_marked_integral {m B L : Side} {j : ℕ} {ho : Odd L.val}
    {Y : Pricing j L ho (Thread j)} {e : ℝ}
    (P : Grasp Y B e) (size : P.roundZ≤(CSide m B).val)
    (hEven : Even (CSide m B).val) (hn : 1<(CSide m B).val)
    (r β : ℝ) (hr : 0<r) (hsmall : r≤1/1000)
    (F : GaugeField (CSide m B*2)→Grassmann (CSide m B)) (hF : Tame F)
    (start : Orbit (CSide m B)→Phys (CSide m B))
    (hstart : start =ᵐ[city (CSide m B)] fun y =>
      fixedWeight cutoffPlateau r β y.1 • changeM P y.1 babyM)
    (hroof : ∀ y : Orbit (CSide m B),fixedWeight cutoffPlateau r β y.1≠0→Guard y.1 e) :
    (∫ y,FixedLiteralMark.read (CSide m B) (F (CityLiteralRead.literalize y)) (start y)
      ∂city (CSide m B)) =
        (Real.exp (-β*(Fintype.card (YM.Lattice.Face (YM.Lattice.Per (More (CSide m B)))):ℝ)):ℂ)*
        latticeIntegral β (physicalCutoff r) F / massIntegral (CSide m B) := by
  exact CityLiteralRead.city_literal_raw β (physicalCutoff r) _ F hF (physicalCutoff_valid hr hsmall) _
    (selected_marked_ae P size hEven hn r β hr hsmall F start hstart hroof)

end Paper.FixedLiteralCompleteRead

namespace Paper.FixedLiteralCompleteRead
open YM.CF YM.CF.Cube YM.CF.Brace YM.CF.Paige YM.CF.Phase YM.CF.Scree YM.CF.Skye
open YM.CF.Vale YM.CF.Py.FixedCollar YM.CF.SplitFlag.SoftStart
open MeasureTheory
open scoped ComplexOrder

/-- The actual native physical period is even by definition, not a
restriction of the selected family; all sides are positive. -/
lemma actual_period (m B : Side) : Even (CSide m B).val ∧ 1<(CSide m B).val := by
  change Even (m.val*2*B.val) ∧ 1<m.val*2*B.val
  refine ⟨(even_two.mul_left _).mul_right _,?_⟩
  have hm := m.property
  have hb := B.property
  have hprod : 1≤m.val*B.val := Nat.mul_pos hm hb
  calc
    1 < 2*(m.val*B.val) := by omega
    _ = m.val*2*B.val := by ring

end Paper.FixedLiteralCompleteRead

namespace Paper.FixedLiteralCompleteRead
open YM YM.CF YM.CF.Fock YM.CF.Scree YM.CF.Skye YM.CF.SU YM.CF.Tulip YM.CF.Dial
open YM.CF.Phase YM.CF.Cube YM.CF.Paige YM.CF.Lat YM.CF.Brace YM.CF.Spire YM.Lattice
open YM.CF.Py.FixedCollar YM.CF.SplitFlag.SoftStart
open Matrix Complex MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
attribute [local instance] opCStarAlgebra

/-- Same selected density on numerator and vacuum, yielding the
literal normalized expectation at the original β. This cancels the
explicit common absolute orientation and Wilson normalization only
*after* each unnormalized CITY integral is established. -/
theorem selected_expectation {m B L : Side} {j : ℕ} {ho : Odd L.val}
    {Y : Pricing j L ho (Thread j)} {e : ℝ}
    (P : Grasp Y B e) (size : P.roundZ≤(CSide m B).val)
    (r β : ℝ) (hr : 0<r) (hsmall : r≤1/1000)
    (F : GaugeField (CSide m B*2)→Grassmann (CSide m B)) (hF : Tame F)
    (start : Orbit (CSide m B)→Phys (CSide m B))
    (hstart : start =ᵐ[city (CSide m B)] fun y =>
      fixedWeight cutoffPlateau r β y.1 • changeM P y.1 babyM)
    (hroof : ∀ y : Orbit (CSide m B),fixedWeight cutoffPlateau r β y.1≠0→Guard y.1 e) :
    let N:=CSide m B
    let vac := ∫ y,FixedLiteralMark.read N 1 (start y) ∂city N
    let obs := ∫ y,FixedLiteralMark.read N (F (CityLiteralRead.literalize y)) (start y) ∂city N
    0<vac ∧ obs/vac=expectation β (physicalCutoff r) F := by
  obtain ⟨hEven,hn⟩:=actual_period m B
  let N:=CSide m B
  let a : ℂ := Real.exp (-β*(Fintype.card (YM.Lattice.Face (YM.Lattice.Per (More N))):ℝ))
  have hC := physicalCutoff_valid hr hsmall
  have hobs := selected_marked_integral P size hEven hn r β hr hsmall F hF start hstart hroof
  have hvac := selected_marked_integral P size hEven hn r β hr hsmall
    (fun _=>1) (tame_const _) start hstart hroof
  have hp := ((step03 (N:=N)).2.2.1 β (physicalCutoff r) hC).2.1
  have hm := mass_ne N
  have ha : 0<a := by exact_mod_cast Real.exp_pos _
  have hV : latticeIntegral (N:=N) β (physicalCutoff r) (fun _=>1)≠0 := by
    intro h; rw [h,zero_div] at hp; exact (lt_irrefl _ hp)
  dsimp only
  rw [hvac,hobs]
  refine ⟨?_,?_⟩
  · rw [mul_div_assoc]; exact mul_pos ha hp
  · unfold expectation
    field_simp [ha.ne',hm,hV]

end Paper.FixedLiteralCompleteRead
