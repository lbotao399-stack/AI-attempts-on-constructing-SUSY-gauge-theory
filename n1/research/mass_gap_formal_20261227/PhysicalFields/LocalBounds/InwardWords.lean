import LocalBounds.BarePair
import LocalBounds.FullOrbit
import LocalBounds.EndpointWords

/-!
# The unfiltered words with inward logarithmic parameter

Velocity is positive in N and M. The sign of the inward derivative
is applied by SmearedPair.inward. The plus sign between the two odd
products includes the negative velocity of the second site.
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

variable [CompleteSpace B]

def Compose.inwardWord (x : ℕ → ℝ → physicalSite q z w) (e : ℝ)
    (i : Fin 8) (t : ℝ) : Op H :=
  limUnder atTop (siteBlock 0 x x e i (Real.exp (-t)))

def Compose.inwardU (x : ℕ → ℝ → physicalSite q z w) (e : ℝ) (t : ℝ) : Op H :=
  inwardWord x e 4 t + inwardWord x e 5 t

def Compose.inwardN (x : ℕ → ℝ → physicalSite q z w) (e : ℝ) (t : ℝ) : Op H :=
  halfDistance (-t) • (inwardWord x e 6 t - inwardWord x e 7 t)

def Compose.inwardM (x : ℕ → ℝ → physicalSite q z w) (e : ℝ) (t : ℝ) : Op H :=
  halfDistance (-t) • (inwardWord x e 0 t - inwardWord x e 1 t +
    (inwardWord x e 2 t + inwardWord x e 3 t))

def Compose.inwardPair (he : 0 < e) (hx : ∀ j, weakSite B v (x j)) (j : ℕ) :
    SmearedPair (Ops D) (B × ℝ) 0 (bareP g he.le z) (bareQ q he.le z) :=
  barePair he (full_orbit (hx j))

theorem Compose.inward_U (he : 0 < e) (hx : ∀ j, weakSite B v (x j)) (j : ℕ) (t : ℝ) :
    (inwardPair he hx j).W (-t) = siteBlock 0 x x e 4 (Real.exp (-t)) j +
      siteBlock 0 x x e 5 (Real.exp (-t)) j := by
  change cutWord s he.le ((x j (halfDistance (-t))).W (x j (-halfDistance (-t))) 0) = _
  simp only [SeparatedSite.W,SeparatedSite.U,map_add,siteBlock,cutAt,dif_pos he]
  rfl

theorem Compose.inward_N (he : 0 < e) (hx : ∀ j, weakSite B v (x j)) (j : ℕ) (t : ℝ) :
    (inwardPair he hx j).N (-t) = halfDistance (-t) •
      (siteBlock 0 x x e 6 (Real.exp (-t)) j - siteBlock 0 x x e 7 (Real.exp (-t)) j) := by
  change (halfDistance (-t) : ℂ) • cutWord s he.le
    ((x j (halfDistance (-t))).N (x j (-halfDistance (-t))) 0) = _
  simp only [Complex.coe_smul,SeparatedSite.N,map_sub,siteBlock,cutAt,dif_pos he]
  rfl

theorem Compose.inward_M (he : 0 < e) (hx : ∀ j, weakSite B v (x j)) (j : ℕ) (t : ℝ) :
    (inwardPair he hx j).M (-t) = halfDistance (-t) •
      (siteBlock 0 x x e 0 (Real.exp (-t)) j - siteBlock 0 x x e 1 (Real.exp (-t)) j +
       (siteBlock 0 x x e 2 (Real.exp (-t)) j + siteBlock 0 x x e 3 (Real.exp (-t)) j)) := by
  change (halfDistance (-t) : ℂ) • cutWord s he.le
    ((x j (halfDistance (-t))).M (x j (-halfDistance (-t))) 0) = _
  simp only [Complex.coe_smul,SeparatedSite.M,map_sub,map_add,siteBlock,cutAt,dif_pos he]
  rfl

theorem Compose.inward_U_limit (he : 0 < e) (hx : ∀ j, weakSite B v (x j))
    (hc : ∀ i r, 0 < r → CauchySeq (siteBlock 0 x x e i r)) (t : ℝ) :
    Tendsto (fun j => (inwardPair he hx j).W (-t)) atTop (𝓝 (inwardU x e t)) := by
  simp_rw [inward_U]
  exact (cauchy_lim (hc 4 _ (Real.exp_pos _))).add (cauchy_lim (hc 5 _ (Real.exp_pos _)))

theorem Compose.inward_start (he : 0 < e) (hx : ∀ j, weakSite B v (x j))
    (hc : ∀ i r, 0 < r → CauchySeq (siteBlock 0 x x e i r))
    (hp : CauchySeq (fun j => cutAt s e (x j (1/2)).a))
    (hm : CauchySeq (fun j => cutAt s e (x j (-(1/2))).a))
    (h : cauchySix (separatedSix v x x) 1 e) :
    inwardU x e 0 = startWord v x x e := by
  have hl := (((cauchy_lim hp).add (cauchy_lim hm)).const_smul v).add (cauchy_far h)
  refine tendsto_nhds_unique (inward_U_limit he hx hc 0) (hl.congr' ?_)
  filter_upwards with j
  rw [SmearedPair.uncentered,neg_zero,show halfDistance 0 = 1/2 by simp [halfDistance]]
  change _ = cutWord s he.le ((x j (1/2)).U (x j (-(1/2))))
  rw [SeparatedSite.split _ _ v,map_add,map_smul,map_add,SeparatedSite.W,SeparatedSite.U,map_add]
  simp only [cutAt,dif_pos he,separatedSix]
  rfl

#print axioms XuGap.Compose.inward_U
#print axioms XuGap.Compose.inward_N
#print axioms XuGap.Compose.inward_M
#print axioms XuGap.Compose.inward_U_limit
#print axioms XuGap.Compose.inward_start
end XuGap
