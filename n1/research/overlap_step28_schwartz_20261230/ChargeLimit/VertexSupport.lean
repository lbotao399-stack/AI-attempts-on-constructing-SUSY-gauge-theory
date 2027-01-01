import ChargeLimit.VertexEntries

/-! At most twelve real free axes touch a face and six faces contain a fixed axis. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

def stars (i : I N) := Force.incident (idx N i).1

def touched (p : Face N) := Finset.univ.filter (fun i : I N => visits p (idx N i).1)

lemma touched_card (p : Face N) : (touched p).card ≤ 12 := by
  let s : Fin 4 × Fin 3 → Index N := fun k => (slot p k.1,k.2)
  have hh : (touched p).image (idx N) ⊆ Finset.univ.image s := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_,he⟩ := Finset.mem_filter.mp hi
    rcases he with h|h|h|h
    · exact Finset.mem_image.mpr ⟨(0,i.2),Finset.mem_univ _,Prod.ext h rfl⟩
    · exact Finset.mem_image.mpr ⟨(1,i.2),Finset.mem_univ _,Prod.ext h rfl⟩
    · exact Finset.mem_image.mpr ⟨(2,i.2),Finset.mem_univ _,Prod.ext h rfl⟩
    exact Finset.mem_image.mpr ⟨(3,i.2),Finset.mem_univ _,Prod.ext h rfl⟩
  rw [← Finset.card_image_of_injective _ (idx N).injective]
  exact (Finset.card_le_card hh).trans (Finset.card_image_le.trans (by simp))

lemma member {i : I N} {p : Face N} : i ∈ touched p ↔ visits p (idx N i).1 := by
  simp [touched]

lemma stars_six (i : I N) : (stars i).card = 6 := Force.six_faces _

lemma active {i : I N} {p : Face N} (hp : p ∈ faces N) :
    p ∈ stars i ↔ i ∈ touched p := by
  rw [stars,Force.hit_iff,member,and_iff_right (Finset.mem_filter.mp hp).2]

end ChargeLimit.FreeHessian
