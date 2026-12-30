import EbWGraph
import EbLimit

/-! Separate graph continuity also gives uniqueness of the extension. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate
variable {T : Theory} {I : Type} {E : I → T.U.smooth} {K : Kernel T I}
variable {v w : T.U.smooth} {B D : MatrixForm T}

theorem graph_of_near {x : ℕ → I →₀ ℂ} (h : Near E atTop x v) :
    Converges T (fun n => read E (x n)) v := by
  intro k
  simpa only [map_sub,Submodule.coe_sub,norm_sub_rev (T.U.energy k v : T.H)]
    using tendsto_iff_norm_sub_tendsto_zero.mp (h k)

theorem ket_limit {V : T.L} {N m : ℕ} {u : ℕ → T.U.smooth}
    (a : Bilateral T B V N m) (j : Converges T u v) (f : Test) (k : ℕ) (w : T.U.smooth) :
    Tendsto (fun n => B V f (T.U.energy k (u n)) w) atTop
      (𝓝 (B V f (T.U.energy k v) w)) := by
  obtain ⟨C,s,_,d⟩ := a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have z := ((j (N+k)).const_mul (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f)).mul_const
    ‖(T.U.energy m w : T.H)‖
  rw [mul_zero,zero_mul] at z
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) z
  have h := d f (T.U.energy k (v - u n)) w
  rw [← sum_energy,map_sub,map_sub,LinearMap.sub_apply] at h
  rw [norm_sub_rev]
  exact h

theorem unique (h : Core T (Submodule.span ℂ (Set.range E))) (b : Matches E K B)
    (d : Matches E K D) (a : ∀ V, ∃ N m, Bilateral T B V N m)
    (c : ∀ V, ∃ N m, Bilateral T D V N m) : B = D := by
  refine LinearMap.ext fun V => LinearMap.ext fun f => LinearMap.ext fun v =>
    LinearMap.ext fun w => ?_
  obtain ⟨N,m,p⟩ := a V
  obtain ⟨L,r,q⟩ := c V
  obtain ⟨x,hx⟩ := near_exists h v
  obtain ⟨y,hy⟩ := near_exists h w
  have eq (z : I →₀ ℂ) : B V f (read E z) w = D V f (read E z) w := by
    have u := bra_limit p (graph_of_near hy) f 0 (read E z)
    have j := bra_limit q (graph_of_near hy) f 0 (read E z)
    exact tendsto_nhds_unique (u.congr (fun n => (b V f z (y n)).trans (d V f z (y n)).symm)) j
  have t := ket_limit p (graph_of_near hx) f 0 w
  exact tendsto_nhds_unique (t.congr (fun n => eq (x n))) (ket_limit q (graph_of_near hx) f 0 w)

#print axioms WordEstimate.graph_of_near
#print axioms WordEstimate.ket_limit
#print axioms WordEstimate.unique
end WordEstimate
