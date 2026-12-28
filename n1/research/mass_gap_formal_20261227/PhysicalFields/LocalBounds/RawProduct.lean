import LocalBounds.AllBlocks
/-! Raw products of the four sampled slots. No frame, charge
descent, band projection or chosen finite part occurs here.
The scalar slot is evaluated at the centered label plus v. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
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
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
variable {σ : ℝ} {x₀ : ℕ → ℝ → physicalSite q z w}


def Compose.rawFactor (q : Charges g F.grade) (ℓ : Fin 4 → Λ) (v : ℂ)
    (w : Momentum) (r : ℝ) (j : ℕ) (i : Fin 4) : Ops D :=
  if i = 0 then radialScalar q (ℓ 0) w v j r
  else siteRead g q.positive (F.point (ℓ i)) j (coordinates (r • w))

def Compose.rawProduct (q : Charges g F.grade) (ℓ : Fin 4 → Λ) (v : ℂ)
    (w : Momentum) (i : Fin 8) (t : ℝ) (j : ℕ) : Ops D :=
  let r := halfDistance (-t)
  rawFactor q ℓ v w r j (siteTag i false) * rawFactor q ℓ v w (-r) j (siteTag i true)

def Compose.rawU (q : Charges g F.grade) (ℓ : Fin 4 → Λ) (v : ℂ)
    (w : Momentum) (t : ℝ) (j : ℕ) : Ops D :=
  rawProduct q ℓ v w 4 t j + rawProduct q ℓ v w 5 t j

def Compose.rawN (q : Charges g F.grade) (ℓ : Fin 4 → Λ) (v : ℂ)
    (w : Momentum) (t : ℝ) (j : ℕ) : Ops D :=
  (halfDistance (-t) : ℂ) • (rawProduct q ℓ v w 6 t j - rawProduct q ℓ v w 7 t j)

def Compose.rawM (q : Charges g F.grade) (ℓ : Fin 4 → Λ) (v : ℂ)
    (w : Momentum) (t : ℝ) (j : ℕ) : Ops D :=
  let B := fun i => rawProduct q ℓ v w i t j
  (halfDistance (-t) : ℂ) • (B 0 - B 1 + (B 2 + B 3))

theorem Compose.raw_factor (hx : siteComponents F ℓ v x₀) (r : ℝ) (j : ℕ) :
    rawFactor q ℓ v w r j =
      ![((x₀ j r).center 0).s,(x₀ j r).a,(x₀ j r).e,(x₀ j r).b] := by
  funext i
  obtain ⟨hs,ha,he,hb⟩ := hx j r
  fin_cases i
  · change _ = (x₀ j r).s - (0:ℂ) • (1 : Ops D)
    have alg {E : Type} [AddCommGroup E] [Module ℂ E] (a b c : E)
        (h : a - v • c = b) : b + v • c = a - (0:ℂ) • c := by
      rw [zero_smul,sub_zero,sub_eq_iff_eq_add.mp h]
    exact alg (x₀ j r).s _ (1 : Ops D) hs
  · exact ha.symm
  · exact he.symm
  · exact hb.symm

theorem Compose.raw_product (hx : siteComponents F ℓ v x₀) (i : Fin 8) (t : ℝ) (j : ℕ) :
    rawProduct q ℓ v w i t j = siteWord 0 x₀ x₀ i (Real.exp (-t)) j := by
  unfold rawProduct
  dsimp only
  rw [raw_factor hx,raw_factor hx]
  fin_cases i <;> rfl

theorem Compose.raw_product_limit (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x₀)
    (he : 0 < e) (i : Fin 8) (t : ℝ) :
    Tendsto (fun j => cutAt s e (rawProduct q ℓ v w i t j)) atTop (𝓝 (inwardWord x₀ e i t)) := by
  simp only [raw_product hx]
  exact cauchy_lim (restored_cauchy_all loc hw hu hx he i (Real.exp_pos (-t)))

#print axioms XuGap.Compose.raw_factor
#print axioms XuGap.Compose.raw_product
#print axioms XuGap.Compose.raw_product_limit
end XuGap
