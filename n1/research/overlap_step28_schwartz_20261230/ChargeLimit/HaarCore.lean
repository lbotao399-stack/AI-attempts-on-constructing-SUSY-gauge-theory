import ChargeLimit.HaarRegular

/-! Localize both the tested function and the translating kernel on smaller neighborhoods. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

namespace Regular
variable (P : Regular E)

abbrev S := closedBall (1:Links E) P.a
abbrev U := closedBall (0:Space E) P.a

lemma injective (hx : x ∈ P.S) : InjOn (shift x) P.U := by
  intro u hu v hv he
  have hh : put u = put v := by rw [← P.move x hx u hu,he,P.move x hx v hv]
  rw [← P.read u hu,hh,P.read v hv]

structure Core where
  d : ℝ
  pos : 0 < d
  le : d ≤ P.a
  cover : ∀ y ∈ closedBall (1:Links E) d, get y ∈ P.U ∧ put (get y) = y
  restrict : ∀ y ∈ closedBall (1:Links E) d, ∀ v ∈ closedBall (0:Space E) d,
    y * (put v)⁻¹ ∈ P.S

lemma core : Nonempty P.Core := by
  let p : Links E × Space E := (1,0)
  have h : Continuous (fun q : Links E × Space E => q.1 * (put q.2)⁻¹) :=
    continuous_fst.mul ((put_cont E).comp continuous_snd).inv
  have hm : ∀ᶠ q in 𝓝 p, q.1 * (put q.2)⁻¹ ∈ P.S :=
    (h.tendsto p).eventually (closedBall_mem_nhds_of_mem (by simpa [p] using P.pos))
  have hu : ∀ᶠ g : Links E in 𝓝 1, get g ∈ P.U :=
    (get_cont E).eventually (by rw [get_one]; exact closedBall_mem_nhds _ P.pos)
  obtain ⟨a,ha,h⟩ := joint (hm.and ((continuous_fst.tendsto p).eventually (hu.and (right E))))
  have hd := lt_min ha P.pos
  have hs : min a P.a ≤ a := min_le_left _ _
  exact ⟨⟨_,hd,min_le_right _ _,
    fun y hy => (h y (closedBall_subset_closedBall hs hy) _ (mem_closedBall_self ha.le)).2,
    fun y hy v hv => (h y (closedBall_subset_closedBall hs hy) v (closedBall_subset_closedBall hs hv)).1⟩⟩

end Regular

end ChargeLimit.LocalHaar
