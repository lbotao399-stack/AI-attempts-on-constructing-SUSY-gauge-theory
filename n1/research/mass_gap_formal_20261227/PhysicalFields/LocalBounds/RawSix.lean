import LocalBounds.PhysicalPair

/-!
# A common sequence of six whole-word compressions

Only the physical cutoff is applied here. Cauchy convergence identifies
the unfiltered block before any inverse multiplier is chosen.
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

def Compose.cutAt (s : Sector D) (e : ℝ) : Ops D →ₗ[ℂ] Op H :=
  if he : 0 < e then cutWord s he.le else 0

def Compose.separatedSix (v : ℂ) (x y : ℕ → ℝ → physicalSite q z w)
    (j : ℕ) : Products (Op H) where
  bs r e := cutAt s e ((x j (r/2)).b * ((y j (-(r/2))).center v).s)
  sb r e := cutAt s e (((x j (r/2)).center v).s * (y j (-(r/2))).b)
  ea r e := cutAt s e ((x j (r/2)).e * (y j (-(r/2))).a)
  ae r e := cutAt s e ((x j (r/2)).a * (y j (-(r/2))).e)
  asig r e := cutAt s e ((x j (r/2)).a * ((y j (-(r/2))).center v).s)
  siga r e := cutAt s e (((x j (r/2)).center v).s * (y j (-(r/2))).a)

def Compose.limitSix (P : ℕ → Products (Op H)) : Products (Op H) where
  bs r e := limUnder atTop fun j => (P j).bs r e
  sb r e := limUnder atTop fun j => (P j).sb r e
  ea r e := limUnder atTop fun j => (P j).ea r e
  ae r e := limUnder atTop fun j => (P j).ae r e
  asig r e := limUnder atTop fun j => (P j).asig r e
  siga r e := limUnder atTop fun j => (P j).siga r e

def Compose.cauchySix (P : ℕ → Products (Op H)) (r e : ℝ) : Prop :=
  CauchySeq (fun j => (P j).bs r e) ∧
  CauchySeq (fun j => (P j).sb r e) ∧
  CauchySeq (fun j => (P j).ea r e) ∧
  CauchySeq (fun j => (P j).ae r e) ∧
  CauchySeq (fun j => (P j).asig r e) ∧
  CauchySeq (fun j => (P j).siga r e)

theorem Compose.cauchy_lim {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {f : ℕ → Y} (hf : CauchySeq f) : Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hf
  rwa [hy.limUnder_eq]

theorem Compose.cauchy_middle {P : ℕ → Products (Op H)} {r : ℝ} (h : cauchySix P r e) :
    Tendsto (fun j => (P j).m r e) atTop (𝓝 ((limitSix P).m r e)) := by
  obtain ⟨a,b,c,d,_,_⟩ := h
  exact (((cauchy_lim a).sub (cauchy_lim b)).add
    ((cauchy_lim c).add (cauchy_lim d))).const_smul (r/2)

theorem Compose.cauchy_far {P : ℕ → Products (Op H)} {r : ℝ} (h : cauchySix P r e) :
    Tendsto (fun j => (P j).asig r e + (P j).siga r e) atTop
      (𝓝 ((limitSix P).asig r e + (limitSix P).siga r e)) :=
  (cauchy_lim h.2.2.2.2.1).add (cauchy_lim h.2.2.2.2.2)

theorem Compose.physical_middle (he : 0 < e) (d : CompactTransfer) (j : ℕ)
    (tests : PairTests (x j) (y j) v (waveRead m he.le d) B) (t : ℝ) :
    (physicalPair he d tests).M t = (separatedSix v x y j).m (Real.exp t) e := by
  change (halfDistance t : ℂ) • cutWord s he.le
    ((x j (halfDistance t)).M (y j (-halfDistance t)) v) = _
  simp only [Complex.coe_smul,SeparatedSite.M,map_add,map_sub,Products.m,halfDistance,
    separatedSix,cutAt,dif_pos he]

theorem Compose.physical_far (he : 0 < e) (d : CompactTransfer) (j : ℕ)
    (tests : PairTests (x j) (y j) v (waveRead m he.le d) B) (t : ℝ) :
    (physicalPair he d tests).W t =
      operatorTest m e d ((separatedSix v x y j).asig (Real.exp t) e +
        (separatedSix v x y j).siga (Real.exp t) e) := by
  change operatorTest m e d (cutWord s he.le
    ((x j (halfDistance t)).W (y j (-halfDistance t)) v)) = _
  simp only [SeparatedSite.W,SeparatedSite.U,map_add,halfDistance,separatedSix,cutAt,dif_pos he]
  rfl

#print axioms XuGap.Compose.cauchy_lim
#print axioms XuGap.Compose.cauchy_middle
#print axioms XuGap.Compose.cauchy_far
#print axioms XuGap.Compose.physical_middle
#print axioms XuGap.Compose.physical_far
end XuGap
