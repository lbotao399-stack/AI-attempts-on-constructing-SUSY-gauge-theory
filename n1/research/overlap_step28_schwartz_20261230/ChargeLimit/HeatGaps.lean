import ChargeLimit.HeatFlow
import ChargeLimit.HeatPointLimit

/-! Residual forward displacements after putting a heat e on each
side of every insertion. Each interior configuration has such a
split, and a fixed split persists in an open neighborhood. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Complex
variable {n : ℕ} {z : ComplexPoints (n+1)} {e d : ℝ}

def gap (e : ℝ) (u v : Four) := v - u - tick (e+e)

def Fits (e : ℝ) (z : ComplexPoints (n+1)) :=
  Scale e ∧ ∀ i : Fin n, gap e (z i.castSucc) (z i.succ) ∈ future

lemma Fits.open_set (n : ℕ) (e : ℝ) : IsOpen {z : ComplexPoints (n+1) | Fits e z} := by
  simp only [Fits,setOf_and,setOf_forall]
  apply IsOpen.inter (isOpen_const)
  exact isOpen_iInter_of_finite fun i =>
    future_open.preimage (f:=fun z : ComplexPoints (n+1) => gap e (z i.castSucc) (z i.succ))
      (by unfold gap; fun_prop)

lemma Fits.tail {w : ComplexPoints (n+1+1)} (h : Fits e w) :
    Fits e (fun i : Fin (n+1) => w i.succ) :=
  ⟨h.1,fun i => h.2 i.succ⟩

lemma Fits.first {w : ComplexPoints (n+1+1)} (h : Fits e w) :
    gap e (w 0) (w (Fin.succ 0)) ∈ future := h.2 0

lemma step_vertical (i : Fin n) (d : ℝ) :
    vertical (n+1) d i.succ - vertical (n+1) d i.castSucc = tick d := by
  funext μ
  by_cases h : μ = 3
  · simp [vertical,shifted,tick,h]
    ring
  simp [vertical,shifted,tick,h,Physical.atTime]

lemma fits_margin (hd : Scale d) (hz : z - vertical (n+1) d ∈ tube (n+1)) : Fits (d/2) z := by
  refine ⟨hd.half,fun i => ?_⟩
  have h := imaginary_diff hz i.castSucc i.succ Fin.castSucc_lt_succ
  have he : gap (d/2) (z i.castSucc) (z i.succ) =
      (z - vertical (n+1) d) i.succ - (z - vertical (n+1) d) i.castSucc := by
    rw [gap,add_halves,← step_vertical i,Pi.sub_apply,Pi.sub_apply]
    abel
  rw [he]
  change strictFuture (vectorIm _)
  rw [vectorIm_sub]
  exact h

theorem margin_exists {k : ℕ} {w : ComplexPoints k} (hw : w ∈ tube k) :
    ∃ d, Scale d ∧ w - vertical k d ∈ tube k := by
  have hc : Continuous (fun d : ℝ => w - vertical k d) :=
    ((continuous_const (y:=w)).sub (continuous_ofReal.smul (continuous_const (y:=vertical k 1)))).congr
      fun d => by rw [vertical_smul k d]; rfl
  have ht : ∀ᶠ d : ℝ in 𝓝 0, w - vertical k d ∈ tube k :=
    (hc.tendsto 0).eventually ((tube_open k).eventually_mem (by simpa [vertical_zero] using hw))
  exact (eventually_scale.and (nhdsWithin_le_nhds ht)).exists

theorem fits_exists (hz : z ∈ tube (n+1)) : ∃ e, Fits e z := by
  obtain ⟨d,hd,hu⟩ := margin_exists hz
  exact ⟨_,fits_margin hd hu⟩

lemma gap_split (e s : ℝ) (u v : Four) :
    gap e u v = tick s + gap (e+s) u v + tick s := by
  rw [gap,gap,show e+s+(e+s) = e+e+s+s by ring,tick_add (e+e+s),tick_add (e+e)]
  abel

theorem Flow.gap_join (K : Flow E) {u v : Four} {s : ℝ} (hs : 0 < s)
    (h : gap (e+s) u v ∈ future) :
    K.act (gap e u v) = K.act (tick s) * K.act (gap (e+s) u v) * K.act (tick s) := by
  rw [gap_split e s,K.join _ (future_add_mem (tick_future hs) h) _ (tick_future hs),
    K.join _ (tick_future hs) _ h]

end ChargeLimit.Heat
