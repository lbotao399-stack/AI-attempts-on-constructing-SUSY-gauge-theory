import Su2Schur.Anchored

/-! A fixed external slot or a single marked link suffices to sum the complete derivative family. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Network
open CliffordAlgebra
variable {n l : ℕ}


variable {I J : Type} [Fintype I] [Fintype J]

/-- Endpoint locations may be either all fine slots or just transported coarse origins. -/
def Positioned (x : I → Site n) :=
  ∃ f : I → Slot n, Function.Injective f ∧ ∀ i, (f i).1 = x i

theorem fine_positions (n : ℕ) : Positioned (point (n:=n)) := ⟨id,Function.injective_id,fun _ => rfl⟩

theorem coarse_positions (n : ℕ) : Positioned (Network.root (n:=n)) := by
  refine ⟨fun i => (Network.root i,i.2),?_,fun _ => rfl⟩
  intro i j hij
  have hf := congrArg Prod.fst hij
  have hg := congrArg Prod.snd hij
  exact Prod.ext (congrArg (fun u : Site n × Site 3 => u.1) ((cells n).injective hf)) hg

variable [NeZero n] {x : I → Site n} {y : J → Site n} {F : Chart n → Matrix I J ℂ}
    {d : Window} {b : ℝ}

theorem positions_sum (hx : Positioned x) (a : Label n) {s : ℝ} (hs : 0 < s) :
    ∑ i, decay s (x i) a ≤ slotCost s := by
  obtain ⟨f,hf,he⟩ := hx
  let g := fun i : Slot n => decay s i.1 a
  calc
    _ = ∑ i ∈ Finset.univ.image f, g i := by
      rw [Finset.sum_image hf.injOn]
      exact Finset.sum_congr rfl (fun i _ => by simp only [g,he])
    _ ≤ ∑ i, g i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => (Real.exp_pos _).le)
    _ ≤ _ := slots_sum _ hs

structure LocalKernel (d : Window) (x : I → Site n) (y : J → Site n)
    (F : Chart n → Matrix I J ℂ) (b : ℝ) : Prop where
  analytic : ∀ i j, AnalyticAt ℂ (fun u => F u i j) 0
  value : ∀ i j u, Inside d.radius u →
    HasSum (fun k => homogeneous (fun z => F z i j) k u) (F u i j)
  endpoint : ∀ i, Budget d.radius b
    (fun k => ∑ j, openDegree (x i) (y j) (fun u => F u i j) d.rate k)
  link : ∀ a, Budget d.radius (slotCost (d.rate/2) * b)
    (fun k => ∑ i, ∑ j, markedDegree (x i) (y j) (fun u => F u i j) (d.rate/2) a k)

theorem free_endpoints [Nonempty I] (hx : Positioned x) (hf : Network.Rows d x y F b) :
    LocalKernel d x y F b := by
  obtain ⟨p,hp,hu⟩ := hf
  refine ⟨fun i j => (open_budget (hp i j)).1,fun i j => (open_budget (hp i j)).2.1,?_,?_⟩
  · intro i
    apply Budget.weaken _ (hu i)
    exact Budget.total fun j => ⟨openDegree_nonneg _ _ _ _,(open_budget (hp i j)).2.2⟩
  intro a
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hb := (Finset.sum_nonneg (s:=Finset.univ) fun j _ => (hp i₀ j).nonneg).trans (hu i₀)
  apply Budget.weaken _ ((mul_le_mul_of_nonneg_right (positions_sum hx a (half_pos d.rate_pos)) hb))
  rw [Finset.sum_mul]
  apply Budget.total
  intro i
  apply Budget.weaken _ (mul_le_mul_of_nonneg_left (hu i) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  exact Budget.total fun j => marked_budget (hp i j) a

end XuGap.Su2Construction.Schur
end
