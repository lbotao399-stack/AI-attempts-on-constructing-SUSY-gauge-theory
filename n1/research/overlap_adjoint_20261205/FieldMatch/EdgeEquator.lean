import EdgeMixed

/-! # The fixed-separation cap limit is the uncentered inward word in operator norm -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)


open Continuum (hookTests Point space)
variable {A B : Point s} {v : ℂ} {U T : V}

open UniformGradient
variable {φ one : V} {z₀ : Z} {w : Momentum} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z₀ w}

theorem edgePlace_equator (h₀ : w 0 = 0) (t : ℝ) :
    edgePlace (ordered_coordinates t w) = coordinates ((Real.exp (-t)/2) • w) := by
  have h : jointVector (0,(splitPosition w).2) = w := by
    rw [show (0,(splitPosition w).2) = splitPosition w from Prod.ext h₀.symm rfl,
      jointVector_split]
  rw [edgePlace,ordered_components]
  simp only [smul_smul, show -1/2 * -Real.exp (-t) = Real.exp (-t)/2 by ring]
  have a : ((0,(Real.exp (-t)/2) • (splitPosition w).2) : FourMomentum) =
      (Real.exp (-t)/2) • ((0,(splitPosition w).2) : FourMomentum) :=
    Prod.ext (smul_zero _).symm rfl
  rw [a,map_smul,h]

theorem edge_separated (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (t : ℝ) :
    let a := edgePlace (ordered_coordinates t w)
    |a 0 - (-a) 0| < ‖space a-space (-a)‖ := by
  have hs : ‖space (coordinates w)‖ = 1 := by
    rw [← hw,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_succ (n:=3),h₀,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rfl
  have hx : (coordinates w) 0 = 0 := h₀
  simp only [edgePlace_equator h₀, map_neg,map_smul, Pi.neg_apply,Pi.smul_apply,hx,
    smul_zero,neg_zero,sub_zero,abs_zero,sub_neg_eq_add,← add_smul,add_halves,norm_smul,hs,
    mul_one,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_pos _

theorem edge_ordered_words (hx : siteComponents P₀ ℓ v x) (h₀ : w 0 = 0) (d t : ℝ) :
    let a := edgePlace (ordered_coordinates t w)
    edgeSpatial g₀ q.positive (P₀.point (ℓ 1)) (P₀.point (ℓ 0)) 0 v a (-a) d +
      edgeSpatial g₀ q.positive (P₀.point (ℓ 0)) (P₀.point (ℓ 1)) v 0 a (-a) d =
        inwardU x d t := by
  have h₁ (j : ℕ) (r : ℝ) :
      edgeSite g₀ q.positive (P₀.point (ℓ 1)) 0 (coordinates (r • w)) j = (x j r).a := by
    rw [edgeSite,zero_smul,add_zero,(hx j r).2.1]
  have h₂ (j : ℕ) (r : ℝ) :
      edgeSite g₀ q.positive (P₀.point (ℓ 0)) v (coordinates (r • w)) j =
        ((x j r).center 0).s := by
    rw [edgeSite,← (hx j r).1]
    simp [SeparatedSite.center]
    exact (sub_zero ((x j r).s : Ops J.resolution.smooth)).symm
  dsimp only
  rw [edgePlace_equator h₀,← map_neg,← neg_smul]
  unfold edgeSpatial inwardU inwardWord
  simp_rw [h₁,h₂]
  rfl

theorem edge_cap (same : q.physical = Z₀.fields.susy) (hd : 0 < d)
    (loc : P₀.Local g₀ q.positive hookTests)
    (hx : siteComponents P₀ ℓ v x) (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (hp : P₀.parity (ℓ 0) = false)
    (hs : ∀ e, 0 < e → (P₀.point (ℓ 0)).block e + v • s.P e = C₀.full φ e)
    (ha : ∀ e, 0 < e → (P₀.point (ℓ 1)).block e =
      C₀.full (F.rayCurrent (components (bar z₀))) e)
    (t : ℝ) {α : Type} {p : Filter α} {u : α → Momentum} (hu : Tendsto u p (𝓝 w))
    (ht : ∀ᶠ i in p, 0 < u i 0) :
    Tendsto (fun i => cap_product C₀ φ z₀ d t (u i)) p (𝓝 (inwardU x d t)) := by
  have h : gradePhase (P₀.parity (ℓ 1)) (P₀.parity (ℓ 0)) = 1 := by simp [hp,gradePhase]
  have a (e : ℝ) (he : 0 < e) : (P₀.point (ℓ 1)).block e + (0:ℂ) • s.P e =
      C₀.full (F.rayCurrent (components (bar z₀))) e := by simpa using ha e he
  have hi : ∀ᶠ i in p, 0 < (ordered_coordinates t (u i)).1 := ht.mono fun i hi => by
    rw [ordered_components]
    exact mul_pos (Real.exp_pos _) hi
  rw [← edge_ordered_words q hx h₀ d t]
  exact edge_mixed_boundary q same hd loc h a hs
    (((ordered_coordinates t).continuous.tendsto w).comp hu)
    (by simp [ordered_components,h₀]) hi (edge_separated hw h₀ t)

#print axioms XuGap.EnergyUnits.edgePlace_equator
#print axioms XuGap.EnergyUnits.edge_separated
#print axioms XuGap.EnergyUnits.edge_ordered_words
#print axioms XuGap.EnergyUnits.edge_cap

end EnergyUnits
end XuGap
