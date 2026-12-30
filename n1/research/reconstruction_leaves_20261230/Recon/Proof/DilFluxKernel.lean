import Recon.Proof.DilFluxPoint
import Recon.Proof.DilFluxKernel1

/-! # D3: the flux as an integral over the point of `Θ` -/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit

namespace Recon.Flow

variable {T : Theory}

theorem Kern.away {l : Word T.L} (g : Good l) {y : E4} (h0 : y ≠ 0) (h : ∀ f ∈ tests l, y ∉ tsupport f) : ![0, y] ∈ Regular.Away l 2 := by
  refine ⟨fun i j e => ?_, fun i f hf => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at e ⊢
    · exact h0 e.symm
    · exact h0 e
  · fin_cases i
    · exact g.2 f hf
    · exact h f hf

theorem Kern.pair : Continuous fun p : E4 × E4 => ![p.1, p.2] := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

/-- **D3.** -/
theorem fluxKernel : FluxKernel := by
  intro T K ω cl rep l g
  obtain ⟨G, G1, -, G2, G3⟩ := Regular.point_insert T K ω cl rep 2 l g.1
  refine ⟨fun μ ν u y => G ![0, y] ![u, T.Θ μ ν], fun μ ν u => ?_, fun μ ν u y h0 h f f' hf hf' => ?_, fun F hF u e he => ?_⟩
  · exact (G1 ![u, T.Θ μ ν]).comp (Kern.pair.comp (Continuous.prodMk_right (0 : E4))).continuousOn fun y hy => Kern.away g hy.1 hy.2
  · simpa [List.ofFn_succ] using G3 _ (Kern.away g h0 h) ![u, T.Θ μ ν] ![f, f'] fun i => by fin_cases i <;> assumption
  · refine tendsto_finset_sum _ fun μ _ => tendsto_finset_sum _ fun ν _ => ?_
    obtain ⟨sk, k0⟩ := Shell.good g hF μ ν
    set k := Decay.xT ν (partialT μ F) with hk
    have fr : ∀ f ∈ k :: tests l, (0 : E4) ∉ tsupport f := fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ k0) (g.2 f)
    obtain ⟨r, r0, hr⟩ := Regular.ball_free _ fr
    obtain ⟨⟨ck, dk⟩, -⟩ := sepA_cons.1 sk
    have sub : ∀ x ∈ Metric.ball (0 : E4) r, ∀ y ∈ tsupport k, (x, y) ∈ (fun p : E4 × E4 => ![p.1, p.2]) ⁻¹' Regular.Away l 2 := by
      intro x hx y hy
      rw [mem_ball_zero_iff] at hx
      have ne : x ≠ y := fun e => hr k List.mem_cons_self x hx (e ▸ hy)
      refine ⟨fun i j e => ?_, fun i f hf => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp at e ⊢
        · exact ne e
        · exact ne e.symm
      · fin_cases i
        · exact hr f (List.mem_cons_of_mem _ hf) x hx
        · exact Set.disjoint_left.1 (dk f hf) hy
    have lim := Kern.two_lim (H := fun p => G ![p.1, p.2] ![u, T.Θ μ ν]) ((Regular.away_open l 2).preimage Kern.pair)
      ((G1 ![u, T.Θ μ ν]).comp Kern.pair.continuousOn fun p hp => hp) Metric.isOpen_ball (Metric.mem_ball_self r0) ck sub he
    refine lim.congr' ?_
    filter_upwards [Regular.sep_one sk he fr] with j s
    have w := G2 ![u, T.Θ μ ν] ![e j, k] (by simpa [List.ofFn_succ, tests] using s)
    have w' : ω ((u, e j) :: (T.Θ μ ν, k) :: l) = ∫ x : Fin 2 → E4, G x ![u, T.Θ μ ν] * (e j (x 0) * k (x 1)) := by
      simpa [List.ofFn_succ, Fin.prod_univ_two] using w
    rw [w', ← (volume_preserving_finTwoArrow E4).integral_comp' (g := fun p : E4 × E4 => G ![p.1, p.2] ![u, T.Θ μ ν] * (e j p.1 * k p.2))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have ex : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    change G ![x 0, x 1] _ * _ = _
    rw [ex]; rfl

example : FluxKernel := fluxKernel

end Recon.Flow
