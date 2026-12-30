import Recon.Stmt.Fixed
import Recon.Compose.Tube
import Recon.Proof.CommonShift
import Recon.Proof.Insertion

/-! # Tools for `StripWord`: an invariant vector on the left

`CommonShift`, `Insertion` and the boundary value of the function in the tube, with a vector `u` that the translations fix in place
of the vacuum on the left. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.StripW

open Fixed

variable {T : Theory} {u : T.H}

theorem inv_smooth (hu : u ∈ Inv T) : u ∈ T.U.smooth := by
  change ContDiff ℝ ∞ fun x => T.U.trans x u
  rw [show (fun x => T.U.trans x u) = fun _ => u from funext hu]
  exact contDiff_const

/-- `CommonShift` with `u` on the left. -/
theorem shift_left (hT : Core T) (hu : u ∈ Inv T) {k : ℕ} (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H) (hΦ : IsSmearing T V Φ)
    (a : E4) (P) : ⟪u, Φ (tr (fun _ => a) P)⟫_ℂ = ⟪u, Φ P⟫_ℂ := by
  let w : 𝓢(Fin k → E4, ℂ) →L[ℂ] ℂ := (innerSL ℂ u).comp Φ
  have e : w.comp (tr fun _ => a) = w := by
    refine ContinuousLinearMap.ext_on (SchwartzKernel.products_dense E4 k) ?_
    rintro Q ⟨f, -, hQ⟩
    change ⟪u, Φ (tr (fun _ => a) Q)⟫_ℂ = ⟪u, Φ Q⟫_ℂ
    rw [hΦ f Q hQ, hΦ (fun j => SchwartzMap.compSubConstCLM ℂ a (f j)) (tr (fun _ => a) Q) fun x => by simp [hQ]]
    have o : (⟨T.U.trans a T.Ω, PoincareRep.trans_mem T.Ω.2 a⟩ : T.U.smooth) = T.Ω := Subtype.ext (hT.vacuum_trans a)
    have q := trans_prod hT.laws a V f T.Ω
    rw [o] at q
    rw [← q]
    nth_rewrite 1 [← hu a]
    exact (T.U.trans a).inner_map_map _ _
  exact DFunLike.congr_fun e P

/-- `Insertion` with `u` on the left. -/
theorem insert_left (hP : ProductFunction) (hA : Attach) (hS : ShiftFamily) (hT : Core T) (hu : u ∈ Inv T) (n : ℕ) (V : Fin (n + 1) → T.L)
    (h : Fin (n + 1) → Test) (s : Fin n → Test) (ρ : Test) (hρ : ∫ x, ρ x = 1) :
    ∫ a : Fin (n + 1) → E4, (ρ (a 0) * ∏ j : Fin n, s j (a j.succ - a j.castSucc)) *
      ⟪u, ((List.ofFn fun j => T.field (V j) (SchwartzMap.compSubConstCLM ℂ (a j) (h j))).prod T.Ω : T.H)⟫_ℂ =
    ⟪u, (chain T n V h s : T.H)⟫_ℂ := by
  refine (Ins.average hP hA hS hT.laws hT.vacuum_trans n V h s ρ ⟨u, inv_smooth hu⟩).trans ?_
  have e (x : E4) : ⟪u, T.U.trans x (chain T n V h s : T.H)⟫_ℂ = ⟪u, (chain T n V h s : T.H)⟫_ℂ := by
    rw [Move.inner_trans, hu]
  simp only [e]
  rw [integral_mul_const, hρ, one_mul]

/-- The average of the function in the tube near the real points is a damped chain. -/
theorem at_eps (hP : ProductFunction) (hA : Attach) (hS : ShiftFamily) (hX : Exchange) (hT : Core T) (hu : u ∈ Inv T) {n : ℕ}
    (V : Fin (n + 1) → T.L) (Φ : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] T.H) (hΦ : IsSmearing T V Φ) {ρ : Test} (hρ : ∫ x, ρ x = 1) {κ : ℝ → Test}
    {R : (Fin (n + 1) → Fin 4 → ℂ) → 𝓢(Fin (n + 1) → E4, ℂ)}
    (bR : ∀ ε > 0, ∀ x y : Fin (n + 1) → E4, R (lift ε (re4 x)) y =
        ρ (y 0) * ∏ j : Fin n, κ ε ((y j.succ - x j.succ) - (y j.castSucc - x j.castSucc))) (h : Fin (n + 1) → Test) {ε : ℝ} (ε0 : 0 < ε) :
    ∫ x : Fin (n + 1) → E4, ⟪u, Φ (R (lift ε (re4 x)))⟫_ℂ * ∏ j, h j (x j) = ⟪u, (chain T n V h fun _ => κ ε : T.H)⟫_ℂ := by
  obtain ⟨P, hPx⟩ := hP (n + 1) h
  let w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ := (innerSL ℂ u).comp Φ
  have hw (P) : w P = ⟪u, Φ P⟫_ℂ := rfl
  have a (x : Fin (n + 1) → E4) : ⟪u, Φ (R (lift ε (re4 x)))⟫_ℂ * ∏ j, h j (x j) = P x * w (tr x (R (bd 0 ε))) := by
    have b := boundary_shift (R := R) (ρ := ρ) (κ := κ) bR ε0 x
    change ⟪u, Φ (R (bd x ε))⟫_ℂ * _ = _
    rw [b, shift_left hT hu V Φ hΦ, ← hw, hPx, mul_comm]
  simp only [a]
  rw [hX (n + 1) w P (R (bd 0 ε)), ← insert_left hP hA hS hT hu n V h (fun _ => κ ε) ρ hρ]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have e := hΦ (fun j => SchwartzMap.compSubConstCLM ℂ (a j) (h j)) (tr a P) fun x => by
    simp only [SchwartzMap.compSubConstCLM_apply, hPx, Pi.sub_apply]
  have b := bR ε ε0 0 a
  change R (bd 0 ε) a = _ at b
  simp only [hw, e, b, Pi.zero_apply, sub_zero]

/-- The damped chains tend to the word. -/
theorem chain_lim (hL : ChainLimit) (hT : Core T) (u : T.H) {β : E4 → ℂ} {κ : ℝ → Test} (hβ : ∀ p ∈ forwardCone, β p = 1)
    (hκ : ∀ ε > 0, ∀ p, PoincareRep.symbol (κ ε) p = β p * cexp (-(ε * p 0 : ℝ))) {n : ℕ} (V : Fin (n + 1) → T.L) (h : Fin (n + 1) → Test) :
    Tendsto (fun ε => ⟪u, (chain T n V h fun _ => κ ε : T.H)⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪u, (wd T V h : T.H)⟫_ℂ) := by
  have lim := hL T hT β κ hβ hκ n V h 0
  simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at lim
  exact ((innerSL ℂ u).continuous.tendsto _).comp lim

end Recon.StripW
