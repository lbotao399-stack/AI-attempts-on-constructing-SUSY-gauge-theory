import LocalBounds.OffsetBasis
/-! The two limiting odd words are enough even when the selected
orthogonal probe is not one of the basis spinors. The limits refer
to actual products, with both original scalar insertions restored. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H

variable {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}

variable {x : ℕ → ℝ → physicalSite q z w}

theorem Compose.offset_pair_limit (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents F (frameLabels M label a one R v z w) v x)
    (he : e ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    Tendsto (offsetPair M label (label false (a - v • one)) w v z e t)
      atTop (𝓝 (inwardN x e t)) := by
  have hc := full_cauchy loc hw hu hx he
  have lim := ((cauchy_lim (hc 6 _ (Real.exp_pos (-t)))).sub
    (cauchy_lim (hc 7 _ (Real.exp_pos (-t))))).const_smul (halfDistance (-t))
  refine lim.congr fun j => ?_
  have hS (r : ℝ) : ((x j r).center 0).s =
      radialScalar q (label false (a-v • one)) w v j r := by
    change (x j r).s - (0:ℂ) • (1 : Ops D) = _
    have aux {E : Type} [AddCommGroup E] [Module ℂ E] (u b c : E) (ha : u - v • c = b) :
        u - (0:ℂ) • c = b + v • c := by rw [zero_smul,sub_zero,sub_eq_iff_eq_add.mp ha]
    exact aux (x j r).s _ (1 : Ops D) (hx j r).1
  have hE (r : ℝ) : (x j r).e = radialOffset M label w z j r := (hx j r).2.2.1
  let r := halfDistance (-t)
  change r • (cutAt s e ((x j r).e * ((x j (-r)).center 0).s) -
    cutAt s e (((x j r).center 0).s * (x j (-r)).e)) = _
  rw [hS,hS,hE,hE,← map_sub]
  rfl

theorem Compose.offset_pair_extend (h : sampleLabels M encode label)
    (i : Λ) (w : Momentum) (v : ℂ) (e t : ℝ) (P : Z →ₗ[ℂ] Op H)
    (basis : ∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      Tendsto (offsetPair M label i w v u e t) atTop (𝓝 (P u))) (z : Z) :
    Tendsto (offsetPair M label i w v z e t) atTop (𝓝 (P z)) := by
  have hn := basis _ (Set.mem_insert _ _)
  have hs := basis _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have sum := (hn.const_smul z.1).add (hs.const_smul z.2)
  rw [← map_smul,← map_smul,← map_add,← spin_pair_basis] at sum
  exact sum.congr fun j => (offset_pair_basis h i w v z e t j).symm

variable {Ω A B I E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D₀ : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V Z}

theorem Compose.basis_radial (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (hx : siteComponents F (frameLabels M label a one R v z w) v x)
    (he : e ∈ Ioc (0:ℝ) 1) (K : UnitGradient D₀ S P E)
    (r : E →L[ℂ] Op H) (t : ℝ) (ht : 0 ≤ t)
    (basis : ∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      Tendsto (offsetPair M label (label false (a - v • one)) w v u e t)
        atTop (𝓝 (r ((K.ray u).field t)))) :
    r ((K.ray z).field t) = inwardN x e t := by
  rw [K.hlin z t ht]
  refine tendsto_nhds_unique
    (offset_pair_extend h _ w v e t (r.toLinearMap.comp (K.lin t)) ?_ z)
    (offset_pair_limit loc hw hu hx he t)
  intro u hyp
  have a := basis u hyp
  rw [K.hlin u t ht] at a
  exact a

#print axioms XuGap.Compose.offset_pair_limit
#print axioms XuGap.Compose.offset_pair_extend
#print axioms XuGap.Compose.basis_radial
end XuGap
