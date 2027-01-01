import ChargeLimit.TreeGauge
import ChargeLimit.HaarLiteral

/-! The exact coarse path is held fixed, including higher terms. Solve for the last half-link using the Haar chart. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

def fill (u : ℝ → GaugeField (N*2)) (U : ℝ → GaugeField N) (t : ℝ) :=
  (Haar.coarse N).fill (u t) (U t)

theorem projects (u : ℝ → GaugeField (N*2)) (U : ℝ → GaugeField N) (t : ℝ) :
    fermionLinks (fill u U t) = U t := by
  rw [fill,← Haar.coarse_eq,Haar.Chart.read_fill]

lemma last_half (u : ℝ → GaugeField (N*2)) (U : ℝ → GaugeField N)
    (x : Sites N) (i : Fin 4) (t : ℝ) :
    fill u U t ((Haar.coarse N).slot (x,i)) = (u t (fineSite x,i))⁻¹ * U t (x,i) := by
  rw [fill,Haar.Chart.fill,Haar.put_at]
  change (u t (fineSite x,i))⁻¹ * U t (x,i) * (1:SU2)⁻¹ = _
  simp

theorem Tangent.filled (h : Tangent u D) (k : Tangent U (block D)) :
    Tangent (fill u U) D := by
  suffices ∀ e : Haar.Edge (N*2),
      Path (fun t => fill u U t e) (fun a => D a e.2 e.1) from fun x i => this (x,i)
  intro e
  by_cases he : e ∈ Set.range (Haar.coarse N).slot
  · obtain ⟨⟨x,i⟩,rfl⟩ := he
    simp only [last_half]
    have ht := combine (reverse (h (fineSite x) i)) (k x i)
    have eq : -(fun a => D a i (fineSite x)) + (fun a => block D a i x) =
        fun a => D a i (fineSite x + unitStep i) := by
      funext a
      rw [Pi.add_apply,Pi.neg_apply,block,Whitney.down_formula,neg_add_cancel_left]
    rw [eq] at ht
    exact ht
  have eq (t : ℝ) : fill u U t e = u t e := (Haar.coarse N).away _ _ _ he
  simp only [eq]
  exact h e.1 e.2

theorem fiber (k : Tangent U A) (D : Links (N*2)) :
    block D = A ↔ ∃ u, Tangent u D ∧ ∀ t, fermionLinks (u t) = U t := by
  constructor
  · rintro rfl
    exact ⟨fill (lift D) U,(lifted D).filled k,projects _ _⟩
  rintro ⟨u,h,hp⟩
  have hh := h.push
  rw [funext hp] at hh
  exact hh.unique k

end ChargeLimit.Tree
