import LocalBounds.RayBounds

/-!
# Unit separation and the physical translations of a single component

The same dyadic smears as in the products give single-field limits.
Their identification with the two physical translates is made on the
energy cutoff, before conjugation by the transfer kernel.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {z : Z} {w : Momentum} {v : ℂ}
    {x y : ℕ → ℝ → physicalSite q z w}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem Compose.c2_endpoints {E : EnergyPieces D H} {n : ℕ} {C : ℝ} {b : ContDiffBump (0:ℝ)}
    (h : aligned s E) (S : Spread → SeparatedFields Bool E n C b) (hc : 0 ≤ C)
    (c : Bool → ContDiffBump (0:ℝ)) (R : Spread → ℕ → SeparatedFields Bool E n C b)
    (avg : ∀ a j i, TimeAverageOf ((R a j).field i) ((S a).field i)
      (timeDilate (timeBump (c i)) (2^j)))
    (left : ∀ a : Spread, ∀ j,
      (firstSite v (x j (a.2.val/2)) a.1).act =
        ((S a).field false).smear (timeDilate (timeBump (c false)) (2^j)))
    (right : ∀ a : Spread, ∀ j,
      (secondSite v (y j (-(a.2.val/2))) a.1).act =
        ((S a).field true).smear (timeDilate (timeBump (c true)) (2^j)))
    (he : e ∈ Ioc (0:ℝ) 1) :
    CauchySeq (fun j => cutAt s e (x j (1/2)).a) ∧
    CauchySeq (fun j => cutAt s e (y j (-(1/2))).a) := by
  let X (a : Spread) (j : ℕ) := firstSite v (x j (a.2.val/2)) a.1
  let Y (a : Spread) (j : ℕ) := secondSite v (y j (-(a.2.val/2))) a.1
  obtain ⟨_,_,hu⟩ := unit_words h S hc [false] (by decide) c R avg X (by
    intro a j
    simpa only [X,SeparatedFields.smoothWord,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one] using left a j)
  obtain ⟨_,_,hv⟩ := unit_words h S hc [true] (by decide) c R avg Y (by
    intro a j
    simpa only [Y,SeparatedFields.smoothWord,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one] using right a j)
  exact ⟨(hu (4,⟨1,by simp⟩) e he).1,(hv (5,⟨1,by simp⟩) e he).1⟩

variable {V τ : Type*} [AddCommGroup V] [Module ℂ V]
    {M : PointMultiplet q.physical V τ} {read : ℝ → V →ₗ[ℂ] Op H}

theorem Compose.tested_offset (read : ℝ → V →ₗ[ℂ] Op H) (A : V)
    (a : Momentum) (d : CompactTransfer) :
    operatorTest m e d ((blocks m.tr read).raw e A a) =
      offsetRead ((blocks m.tr read).raw e A) a d := by
  rw [tested_block]
  change offsetRead _ 0 d = _
  unfold offsetRead
  apply integral_congr_ae
  filter_upwards with k
  simp only [add_zero,Orbit.raw,Function.comp_apply,operatorOrbit,blocks,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.id_apply,map_add,Translations.orbit,(m.tr e).mulL,
    (m.tr e).mulR,mul_assoc]

theorem Compose.endpoint_read (he : 0 < e) (d : CompactTransfer)
    (F : ℕ → Ops D) (A : V) (a : Momentum)
    (hc : CauchySeq (fun j => cutAt s e (F j)))
    (eq : limUnder atTop (fun j => cutAt s e (F j)) = (blocks m.tr read).raw e A a) :
    Tendsto (fun j => waveRead m he.le d (F j)) atTop
      (𝓝 (offsetRead ((blocks m.tr read).raw e A) a d)) := by
  have h := cauchy_lim hc
  rw [eq] at h
  rw [← tested_offset]
  simp only [cutAt,dif_pos he] at h
  exact ((operatorTest m e d).continuous.tendsto _).comp h

def Compose.startWord (v : ℂ) (x y : ℕ → ℝ → physicalSite q z w)
    (e : ℝ) : Op H :=
  let P := limitSix (separatedSix v x y)
  v • (limUnder atTop (fun j => cutAt s e (x j (1/2)).a) +
    limUnder atTop (fun j => cutAt s e (y j (-(1/2))).a)) +
      (P.asig 1 e + P.siga 1 e)

theorem Compose.start_limit (he : 0 < e) (d : CompactTransfer)
    (cx : CauchySeq (fun j => cutAt s e (x j (1/2)).a))
    (cy : CauchySeq (fun j => cutAt s e (y j (-(1/2))).a))
    (h : cauchySix (separatedSix v x y) 1 e)
    (tests : ∀ j, PairTests (x j) (y j) v (waveRead m he.le d) B) :
    Tendsto (fun j => (physicalPair he d (tests j)).U) atTop
      (𝓝 (operatorTest m e d (startWord v x y e))) := by
  have hl := (((cauchy_lim cx).add (cauchy_lim cy)).const_smul v).add (cauchy_far h)
  refine (((operatorTest m e d).continuous.tendsto _).comp hl).congr'
    (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply,SmearedPair.unit,physical_far he d j (tests j),
    Real.exp_zero,map_add,map_smul]
  simp only [cutAt,dif_pos he]
  rfl

#print axioms XuGap.Compose.c2_endpoints
#print axioms XuGap.Compose.tested_offset
#print axioms XuGap.Compose.endpoint_read
#print axioms XuGap.Compose.start_limit
end XuGap
