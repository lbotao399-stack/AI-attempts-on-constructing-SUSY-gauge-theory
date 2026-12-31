import TargetReconstruction.Words.Assemble

/-! Integration by parts in a single position of a disjoint word. -/

namespace TargetReconstruction.WardPeriods
open Paper MeasureTheory Words Words.Assembly Periodic
open scoped SchwartzMap LineDeriv ContDiff
noncomputable section

variable {V : Type} {k : ℕ} {u : Fin k → V} {f : Fin k → Test}

def weight (f : Fin k → Test) (x : Fin k → Space) := ∏ j, f j (x j)

theorem weight_support (h : Disjoined (word u f)) : tsupport (weight f) ⊆ box f :=
  closure_minimal (fun _ hx => mem_box hx) (Assembly.compact_box h).isClosed

theorem shift_slot (x : Fin k → Space) (i : Fin k) (a : Space) (t : ℝ) :
    x + t • (Pi.single i a : Fin k → Space) = Function.update x i (x i + t • a) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem weight_deriv (f : Fin k → Test) (i : Fin k) (a : Space) (x : Fin k → Space) :
    HasLineDerivAt ℝ (weight f) (weight (Function.update f i (∂_{a} (f i))) x)
      x (Pi.single i a) := by
  let c := ∏ j ∈ Finset.univ \ {i}, f j (x j)
  have eq (t : ℝ) : weight f (x + t • (Pi.single i a : Fin k → Space)) = f i (x i + t • a) * c := by
    have split (z : Fin k → Space) := product_update f z i (f i)
    simp only [Function.update_eq_self] at split
    rw [shift_slot, weight, split, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (by simpa using (Finset.mem_sdiff.mp hj).2 : j ≠ i)]
  have hd : HasLineDerivAt ℝ (f i) (∂_{a} (f i) (x i)) (x i) a :=
    (SchwartzMap.hasFDerivAt (f i) (x i)).hasLineDerivAt a
  unfold HasLineDerivAt at hd ⊢
  simp_rw [eq]
  rw [weight, product_update]
  exact hd.mul_const c

variable [AddCommGroup V] [Module ℂ V] {G : Points V}

def Smooth (G : Points V) : Prop :=
  ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y}

theorem integrable_weight (hs : Smooth G) (h : Disjoined (word u f)) (v : Fin k → V) :
    Integrable (fun x => weight f x * G k x v) := by
  have hc : Continuous (weight f) :=
    continuous_finsetProd _ fun j _ => (f j).continuous.comp (continuous_apply j)
  have hg : ContinuousOn (fun x => G k x v) (box f) :=
    (hs k v).continuousOn.mono fun _ hx => Assembly.injective h hx
  refine (integrableOn_iff_integrable_of_support_subset (s := box f) ?_).mp
    ((hc.continuousOn.mul hg).integrableOn_compact (Assembly.compact_box h))
  exact fun _ hx => mem_box (left_ne_zero_of_mul hx)

theorem parts_word (hs : Smooth G) (h : Disjoined (word u f))
    (i : Fin k) (a : Space) (v v' : Fin k → V)
    (hd : ∀ x, Function.Injective x →
      HasDerivAt (fun t : ℝ => G k (Function.update x i (x i + t • a)) v) (G k x v') 0) :
    value G (word v' f) = -value G (word v (Function.update f i (∂_{a} (f i)))) := by
  have h' := Assembly.restrict h (below_update (i := i) (a := ∂_{a} (f i))
    (fun j => Set.Subset.refl _) (SchwartzMap.tsupport_lineDerivOp_subset _ _))
  simp only [word, Point.value_fn]
  refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := Pi.single i a)
    (f := weight f) (f' := weight (Function.update f i (∂_{a} (f i))))
    (g := fun x => G k x v) (g' := fun x => G k x v')
    (integrable_weight hs h' v) (integrable_weight hs h v') (integrable_weight hs h v)
    (fun x _ => weight_deriv f i a x) ?_
  intro x hx
  simp only [HasLineDerivAt, shift_slot]
  exact hd x (Assembly.injective h (weight_support h hx))

theorem value_sum (hs : Smooth G) (h : Disjoined (word u f))
    (i : Fin k) (v : Fin 4 → V) :
    value G (word (Function.update u i (∑ μ, v μ)) f) =
      ∑ μ, value G (word (Function.update u i (v μ)) f) := by
  simp only [word, Point.value_fn, MultilinearMap.map_update_sum, Finset.mul_sum]
  exact integral_finsetSum _ fun μ _ => integrable_weight hs h (Function.update u i (v μ))

end
end TargetReconstruction.WardPeriods
