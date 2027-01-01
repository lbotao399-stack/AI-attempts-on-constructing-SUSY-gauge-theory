import B7ActualOldNativeSameRawUndividedFiber432
import Mathlib.MeasureTheory.Constructions.Pi

/-! Original actual local Haar coordinate law for a complete injective
stored read set. Magnetic twist is deterministic conjugation of each
actual original link, not an equality of global gauge densities. -/
noncomputable section
namespace B7ActualOldLocalMagneticRead
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldNativeDoubledNode
variable {n:ℕ}[NeZero n] {I:Type*}[Fintype I]
local instance : Measure.IsMulRightInvariant gaugeHaar:=old_haar_right

def localRead (e:I↪Link n)(U:Config n) : I→SU2 := fun i=>U (e i)
def magneticRead (e:I↪Link n)(Ω:I→SU2)(U:Config n):I→SU2 :=
  fun i=>Ω i*U (e i)*(Ω i)⁻¹

theorem local_read_measure (e:I↪Link n):
    MeasurePreserving (localRead e) (linkMeasure n)
      (Measure.pi (fun _ : I=>gaugeHaar)) := by
  classical
  let R:=Set.range e
  let E:I≃R:=Equiv.ofInjective e e.injective
  letI : Fintype R:=Subtype.fintype (fun j:Link n=>j∈R)
  letI : Fintype {j:Link n//j∉R}:=Subtype.fintype (fun j:Link n=>j∉R)
  have h0:=measurePreserving_piEquivPiSubtypeProd (fun _ : Link n=>gaugeHaar)
    (fun j:Link n=>j∈R)
  have h1:=measurePreserving_fst (μ:=Measure.pi (fun _ : R=>gaugeHaar))
    (ν:=Measure.pi (fun _ : {j:Link n//j∉R}=>gaugeHaar))
  have h2:=(measurePreserving_piCongrLeft (fun _ : R=>gaugeHaar) E).symm
    (MeasurableEquiv.piCongrLeft (fun _ : R=>SU2) E)
  convert h2.comp (h1.comp h0) using 1 <;> rfl

theorem local_magnetic_read_measure (e:I↪Link n)(Ω:I→SU2):
    MeasurePreserving (magneticRead e Ω) (linkMeasure n)
      (Measure.pi (fun _ : I=>gaugeHaar)) := by
  have h0:=local_read_measure e
  have h1:MeasurePreserving (fun u:I→SU2=>fun i=>Ω i*u i*(Ω i)⁻¹)
      (Measure.pi (fun _ : I=>gaugeHaar)) (Measure.pi (fun _ : I=>gaugeHaar)) :=
    measurePreserving_pi _ _ (fun i=> (measurePreserving_mul_right gaugeHaar ((Ω i)⁻¹)).comp
      (measurePreserving_mul_left gaugeHaar (Ω i)))
  exact h1.comp h0

theorem same_local_integral (e:I↪Link n)(Ω:I→SU2)(F:(I→SU2)→ℂ)
    (hF: AEStronglyMeasurable F (Measure.pi (fun _ : I=>gaugeHaar))):
    (∫U,F (localRead e U) ∂linkMeasure n) =
      (∫U,F (magneticRead e Ω U) ∂linkMeasure n) := by
  have hA:=local_read_measure e
  have hP:=local_magnetic_read_measure e Ω
  have hFA:AEStronglyMeasurable F (Measure.map (localRead e) (linkMeasure n)):=by rw [hA.map_eq]; exact hF
  have hFP:AEStronglyMeasurable F (Measure.map (magneticRead e Ω) (linkMeasure n)):=by rw [hP.map_eq]; exact hF
  rw [←integral_map hA.aemeasurable hFA,←integral_map hP.aemeasurable hFP,hA.map_eq,hP.map_eq]

end B7ActualOldLocalMagneticRead
