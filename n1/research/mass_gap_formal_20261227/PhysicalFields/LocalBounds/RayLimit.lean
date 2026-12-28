import LocalBounds.ReadCollision
/-! A fixed band only needs agreement up to a term tending to zero.
No global operator norm on the bystander fields is required. The two
radial words may use different spaces and different recovery maps. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {I A V E W H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {P : Separated I V}

def Compose.localExpansion (U : Fin 2 → AngularWord P Unit) (G : AngularWord P A)
    (u : Fin 2 → ℂ) (a : A) (t : ℝ) : V :=
  (∑ i, u i • (U i).localSum () t) + G.localSum a t

theorem Compose.angular_limit (F : FinitePart) (U : Fin 2 → AngularWord P Unit)
    (G : AngularWord P A) (u : Fin 2 → ℂ) (a : A) (j : V →ₗ[ℂ] H) (f : ℝ → H)
    (small : Tendsto (fun t => f t - j (localExpansion U G u a t)) atTop (𝓝 0)) :
    F.HasValue f (j (meanComponent F U u + G.part F a)) := by
  have hm := F.sum Finset.univ (fun i t => u i • j ((U i).localSum () t))
    (fun i => u i • j ((U i).part F ())) (fun i => ((U i).local_value F j ()).smul (u i))
  have ang : F.HasValue (fun t => j (localExpansion U G u a t))
      (j (meanComponent F U u + G.part F a)) := by
    simp only [localExpansion,meanComponent,map_add,map_sum,map_smul]
    exact hm.add (G.local_value F j a)
  have combined := ang.add (F.of_limit small)
  rw [add_zero] at combined
  apply combined.congr
  filter_upwards with t
  abel

variable [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [CompleteSpace W]

theorem Compose.split_initial (F : FinitePart) (N : WilsonWord E) (M : WilsonWord W)
    (L : E →L[ℂ] H) (B : W →L[ℂ] H) (p q : H →L[ℂ] H)
    (f n m : ℝ → H) {X Y : H}
    (hf : F.HasValue f Y)
    (hn : ∀ t, 0 ≤ t → L (N.field t) = n t)
    (hm : ∀ t, 0 ≤ t → B (M.field t) = m t)
    (integral : ∀ b, 0 ≤ b → X = f b +
      (p (∫ t in (0:ℝ)..b, n t) + q (∫ t in (0:ℝ)..b, m t))) :
    X = Y + (p (L (N.integrated F)) + q (B (M.integrated F))) := by
  have hN := (radial_evaluation F N L hn).map p
  have hM := (radial_evaluation F M B hm).map q
  refine (F.constant _).unique ((hf.add (hN.add hM)).congr ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact (integral b hb).symm

#print axioms XuGap.Compose.angular_limit
#print axioms XuGap.Compose.split_initial
end XuGap
