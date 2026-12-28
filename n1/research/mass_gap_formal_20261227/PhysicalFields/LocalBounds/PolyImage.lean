import LocalBounds.LineImage

/-!
Finite spin multiplets at the level of point forms suffice to move
entire polynomials. The same action carries each adjoint, so no
independent orbit of adjoint approximants is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {U V : H ≃ₗᵢ[ℂ] H} {k : ℕ} {l : Fin k → Λ} {c : Fin k → ℂ} {a : Λ}


def Compose.turnsFamily (F : PointFamily m Λ) (U : H ≃ₗᵢ[ℂ] H) :=
  ∀ a, ∃ (k : ℕ) (l : Fin k → Λ) (c : Fin k → ℂ),
    (∀ i, F.parity (l i) = F.parity a) ∧ turnsPoint F U a l c

theorem Compose.poly_image (h : preservesBands s U) (h' : preservesBands s V)
    (turn : turnsFamily F U) (f : Spacetime → Spacetime)
    (motion : ∀ x, ∀ t : ℝ, ∀ u : D, coreIso h (m.move (x+t • basis 0) u) =
      m.move (f x+t • basis 0) (coreIso h' u))
    (inside : ∀ x, ∀ t : ℝ, x+t • basis 0 ∈ O → f x+t • basis 0 ∈ O')
    (ha : LinePoly F g pos O p A) :
    ∃ B, LinePoly F g pos O' p B ∧ coreIntertwines h' A B := by
  induction ha with
  | read a x q hq =>
    obtain ⟨k,l,c,hl,ht⟩ := turn a
    refine ⟨_,?_,line_image g pos h h' ht x (f x) q (motion x)⟩
    apply line_sum g pos
    intro i _
    refine .scale _ ?_
    rw [← hl i]
    exact .read (l i) _ _ fun t ht => inside x t (hq t ht)
  | zero p => exact ⟨0,.zero _,fun _ => map_zero (coreIso h')⟩
  | @add p A B _ _ ia ib =>
    obtain ⟨C,hc,ha⟩ := ia
    obtain ⟨D,hd,hb⟩ := ib
    refine ⟨C+D,.add hc hd,fun v => ?_⟩
    change coreIso h' (A.act v+B.act v) = C.act _ + D.act _
    rw [map_add,ha v,hb v]
  | @scale c p A _ ia =>
    obtain ⟨B,hb,ha⟩ := ia
    refine ⟨c • B,.scale c hb,fun v => ?_⟩
    change coreIso h' (c • A.act v) = c • B.act _
    rw [map_smul,ha v]
  | @prod p q A B _ _ ia ib =>
    obtain ⟨C,hc,ha⟩ := ia
    obtain ⟨D,hd,hb⟩ := ib
    refine ⟨C*D,.prod hc hd,fun v => ?_⟩
    change coreIso h' (A.act (B.act v)) = C.act (D.act _)
    rw [ha _,hb _]

def Compose.unitPair (V : H ≃ₗᵢ[ℂ] H) : H × H →L[ℝ] H × H :=
  let T := V.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  T.prodMap T

theorem Compose.intertwined_pair (h : preservesBands s V) (vac : V s.Ω = (s.Ω:H))
    (e : coreIntertwines h A B) : unitPair V (vacPair s A) = vacPair s B := by
  have hv : coreIso h s.Ω = s.Ω := Subtype.ext vac
  have a := e s.Ω
  have b := intertwines_dagger h e s.Ω
  rw [hv] at a b
  exact Prod.ext (congrArg Subtype.val a) (congrArg Subtype.val b)

#print axioms XuGap.Compose.poly_image
#print axioms XuGap.Compose.intertwined_pair
end XuGap
