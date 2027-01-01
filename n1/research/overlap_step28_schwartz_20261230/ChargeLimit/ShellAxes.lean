import ChargeLimit.ResponseWard

/-! Canonical inclusion of the Gaussian axes into all link coordinates. -/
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

abbrev I (N : ℕ+) := Axis (Free N)
abbrev U (N : ℕ+) := LocalHaar.Space (Free N)

def idx (N : ℕ+) : I N ↪ Index N where
  toFun i := (i.1.val,i.2)
  inj' := by
    rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ h
    simpa using h

lemma away (i : I N) : (idx N i).1 ∉ range (TreeHaar.reserved N) := i.1.property

lemma complete (i : Index N) (hi : i.1 ∉ range (TreeHaar.reserved N)) :
    i ∈ range (idx N) := ⟨(⟨i.1,hi⟩,i.2),rfl⟩

lemma unit_free (i : I N) : Chart.Free (unit (idx N i)) := by
  intro j hj
  have hn : idx N i ≠ j := by rintro rfl; exact away i hj
  exact if_neg hn

def extend (N : ℕ+) : U N →ₗ[ℝ] Field N where
  toFun u i := if h : i.1 ∉ range (TreeHaar.reserved N) then u ⟨i.1,h⟩ i.2 else 0
  map_add' u v := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' t u := by funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

lemma at_idx (u : U N) (i : I N) : extend N u (idx N i) = u i.1 i.2 :=
  dif_pos (away i)

lemma free (u : U N) : Chart.Free (extend N u) := fun _ h => dif_neg (not_not.mpr h)

lemma extend_axis (i : I N) : extend N (basis (Free N) i) = unit (idx N i) := by
  funext j
  by_cases he : j.1 ∈ range (TreeHaar.reserved N)
  · exact (free _ _ he).trans (unit_free i _ he).symm
  obtain ⟨k,rfl⟩ := complete j he
  rw [at_idx,← Asymptotic.Gaussian.component (basis _ i) k,Module.Basis.repr_self]
  simp [Chart.unit,Finsupp.single_apply]

end ChargeLimit.FreeHessian
