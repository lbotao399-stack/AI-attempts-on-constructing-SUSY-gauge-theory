import LocalBounds.UnitInput

/-!
# Eight ordered products on the common domain

The first six entries are the four middle terms and the two endpoints.
The last two give the unfiltered gradient, before choosing the test.
The parameter set includes all physical separations at least one.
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

abbrev Compose.Spread := Fin 8 × Ici (1:ℝ)

def Compose.firstSite (v : ℂ) (a : physicalSite q z w) : Fin 8 → Ops D :=
  ![a.b,(a.center v).s,a.e,a.a,a.a,(a.center v).s,a.e,(a.center v).s]

def Compose.secondSite (v : ℂ) (a : physicalSite q z w) : Fin 8 → Ops D :=
  ![(a.center v).s,a.b,a.a,a.e,(a.center v).s,a.a,(a.center v).s,a.e]

def Compose.siteWord (v : ℂ) (x y : ℕ → ℝ → physicalSite q z w)
    (i : Fin 8) (r : ℝ) (j : ℕ) : Ops D :=
  firstSite v (x j (r/2)) i * secondSite v (y j (-(r/2))) i

def Compose.siteBlock (v : ℂ) (x y : ℕ → ℝ → physicalSite q z w)
    (e : ℝ) (i : Fin 8) (r : ℝ) (j : ℕ) : Op H :=
  cutAt s e (siteWord v x y i r j)

theorem Compose.c2_sites {E : EnergyPieces D H} {n : ℕ} {C : ℝ} {b : ContDiffBump (0:ℝ)}
    (h : aligned s E) (S : Spread → SeparatedFields Bool E n C b) (hc : 0 ≤ C)
    (c : Bool → ContDiffBump (0:ℝ)) (R : Spread → ℕ → SeparatedFields Bool E n C b)
    (avg : ∀ a j i, TimeAverageOf ((R a j).field i) ((S a).field i)
      (timeDilate (timeBump (c i)) (2^j)))
    (left : ∀ a : Spread, ∀ j,
      (firstSite v (x j (a.2.val/2)) a.1).act =
        ((S a).field false).smear (timeDilate (timeBump (c false)) (2^j)))
    (right : ∀ a : Spread, ∀ j,
      (secondSite v (y j (-(a.2.val/2))) a.1).act =
        ((S a).field true).smear (timeDilate (timeBump (c true)) (2^j))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 8), ∀ r : ℝ, 1 ≤ r → ∀ e ∈ Ioc (0:ℝ) 1,
      CauchySeq (siteBlock v x y e i r) ∧ ∀ j, ‖siteBlock v x y e i r j‖ ≤ M := by
  let F (a : Spread) (j : ℕ) := siteWord v x y a.1 a.2 j
  have hF (a : Spread) (j : ℕ) : (F a j).act = (S a).smoothWord
      (fun i => timeDilate (timeBump (c i)) (2^j)) [false,true] := by
    change (firstSite v (x j (a.2.val/2)) a.1).act *
      (secondSite v (y j (-(a.2.val/2))) a.1).act = _
    rw [left,right]
    simp only [SeparatedFields.smoothWord,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
  obtain ⟨M,hM,hF'⟩ := unit_words h S hc [false,true] (by decide) c R avg F hF
  exact ⟨M,hM,fun i r hr => hF' (i,⟨r,hr⟩)⟩

theorem Compose.six_of_eight {r : ℝ}
    (h : ∀ i, CauchySeq (siteBlock v x y e i r)) :
    cauchySix (separatedSix v x y) r e :=
  ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩

def Compose.gradientWord (v : ℂ) (x y : ℕ → ℝ → physicalSite q z w)
    (e : ℝ) (j : ℕ) (t : ℝ) : Op H :=
  halfDistance t • (siteBlock v x y e 6 (Real.exp t) j -
    siteBlock v x y e 7 (Real.exp t) j)

theorem Compose.physical_gradient (he : 0 < e) (d : CompactTransfer) (j : ℕ)
    (tests : PairTests (x j) (y j) v (waveRead m he.le d) B) (t : ℝ) :
    (physicalPair he d tests).N t = gradientWord v x y e j t := by
  change (halfDistance t : ℂ) • cutWord s he.le
    ((x j (halfDistance t)).N (y j (-halfDistance t)) v) = _
  simp only [Complex.coe_smul,SeparatedSite.N,map_sub,gradientWord,siteBlock,cutAt,dif_pos he]
  rfl

#print axioms XuGap.Compose.c2_sites
#print axioms XuGap.Compose.six_of_eight
#print axioms XuGap.Compose.physical_gradient
end XuGap
