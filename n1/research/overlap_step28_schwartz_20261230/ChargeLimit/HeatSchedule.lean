import ChargeLimit.HeatSpacetime

/-! A different two-sided heat radius in every slot. Adjacent gaps
add the two radii. The resulting tube point converges to zero without
any restriction on their relative sizes. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

variable {k : ℕ} {t r : Times k}

def dates (r : Times k) (i : Fin k) :=
  (∑ j ∈ Finset.univ.filter (· < i), (r j + r j)) + r i

def clockPoint (r : Times k) : ComplexPoints k := fun i => tick (dates r i)

def Spaced (r t : Times (n+1)) :=
  ∀ i : Fin n, t i.succ - t i.castSucc = r i.castSucc + r i.succ

lemma Spaced.tail {r t : Times (n+1+1)} (h : Spaced r t) :
    Spaced (fun i : Fin (n+1) => r i.succ) (fun i => t i.succ) := fun i => h i.succ

lemma Spaced.first {r t : Times (n+1+1)} (h : Spaced r t) :
    t (Fin.succ 0) - t 0 = r 0 + r (Fin.succ 0) := h 0

lemma dates_spaced (r : Times (n+1)) : Spaced r (dates r) := by
  intro i
  have he : Finset.univ.filter (· < i.succ) =
      insert i.castSucc (Finset.univ.filter (· < i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and,
      Fin.lt_def,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
    omega
  rw [dates,dates,he,Finset.sum_insert (by simp)]
  ring

lemma clockPoint_continuous (k : ℕ) : Continuous (clockPoint (k:=k)) := by
  unfold clockPoint tick dates Physical.atTime
  fun_prop

@[simp] lemma clockPoint_zero (k : ℕ) : clockPoint (0 : Times k) = 0 := by
  funext i
  simp [clockPoint,dates]

lemma clockPoint_mem (h : ∀ i, 0 < r i) : clockPoint r ∈ tube k := by
  have hm : StrictMono (dates r) := by
    cases k with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      refine Fin.strictMono_iff_lt_succ.mpr fun i => sub_pos.mp ?_
      rw [dates_spaced r i]
      exact add_pos (h _) (h _)
  apply tube_iff.mpr
  intro i j hij
  change strictFuture (vectorIm (tick (dates r j)) - vectorIm (tick (dates r i)))
  rw [← vectorIm_sub,← tick_sub]
  exact tick_future (sub_pos.mpr (hm hij))

lemma common_split (hr : ∀ i, Scale (r i)) : ∃ e, Scale e ∧ ∀ i, e < r i := by
  have hh : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i, e < r i :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (gt_mem_nhds (hr i).1)
  exact (eventually_scale.and hh).exists

lemma front_gap {u v a b : ℝ} (h : v-u = a+b) (e : ℝ) (x y : X) :
    gap e (front u x) (front v y) = front (a-e) (-x) + front (b-e) y := by
  have ht : v-u-(e+e) = (a-e)+(b-e) := by rw [h]; ring
  have he : tick v - tick u - tick (e+e) = tick (a-e) + tick (b-e) := by
    rw [← tick_sub,← tick_sub,ht,tick_add]
  simp only [gap,front,coord_neg]
  rw [show tick v + coord y - (tick u + coord x) - tick (e+e) =
    tick v - tick u - tick (e+e) + coord y - coord x by abel,he]
  abel

lemma Spaced.fits {r t : Times (n+1)} (h : Spaced r t) (he : Scale e)
    (hr : ∀ i, e < r i) (x : Points (n+1)) : Fits e (fun i => front (t i) (x i)) := by
  refine ⟨he,fun i => ?_⟩
  rw [front_gap (h i)]
  exact future_add_mem (front_mem (sub_pos.mpr (hr _)) _) (front_mem (sub_pos.mpr (hr _)) _)

end ChargeLimit.Heat
