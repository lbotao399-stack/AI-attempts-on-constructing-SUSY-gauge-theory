import CommonRing.OrderedProbes
import CommonRing.Regroup
import CommonRing.CommonPart

/-! Both columns are tested with the same moving words before any finite part. Only their joint finite span is used. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 2000000

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {n : ℕ}
    (a : Fin n → ℝ → ℂ) (w : Fin n → W) (send : W →ₗ[ℂ] V)
    (O : WilsonTable A V) (s : V)

structure MeasuredColumns where
  I : Type
  N : Type
  k : ℝ → Filter N
  live : ∀ t, NeBot (k t)
  L : I → ℝ → N → V →ₗ[ℂ] ℂ
  B : I → ℝ → V →ₗ[ℂ] ℂ
  test : I → V →ₗ[ℂ] ℂ
  inner : ∀ i x, ∀ᶠ t in atTop, Tendsto (fun j => L i t j x) (k t) (𝓝 (B i t x))
  outer : ∀ i x, Tendsto (fun t => B i t x) atTop (𝓝 (test i x))
  detect : ∀ x, (∀ i, test i x = 0) → x = 0
  b : I → ℝ → ℂ
  matchAt : ∀ i, ∀ᶠ t in atTop, Tendsto (fun j =>
    L i t j (O.value s s (1,0) t - send (∑ r, a r t • w r))) (k t) (𝓝 (b i t))
  vanish : ∀ i, Tendsto (b i) atTop (𝓝 0)

def shellColumn {m : ℕ} (x : Fin m → V) : (Fin m → ℂ) →ₗ[ℂ] V where
  toFun u := ∑ i, u i • x i
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp only [Pi.smul_apply,smul_eq_mul,smul_smul,RingHom.id_apply,Finset.smul_sum]

variable {a w send O s} (M : MeasuredColumns a w send O s)

include M in
theorem MeasuredColumns.read (f : V →ₗ[ℂ] ℂ) :
    Tendsto (fun t => f (O.value s s (1,0) t) -
      f (send (∑ r, a r t • w r))) atTop (𝓝 0) := by
  let q := (shellColumn (fun i => O.op i (1,0) s s)).coprod (-(send.comp (shellColumn w)))
  let x (t : ℝ) (_ : M.N) : (Fin O.n → ℂ) × (Fin n → ℂ) :=
    (fun i => O.c i t,fun i => a i t)
  have eq (t : ℝ) (j : M.N) : q (x t j) =
      O.value s s (1,0) t - send (∑ r, a r t • w r) := by
    rw [sub_eq_add_neg]
    rfl
  have h := ordered_detectors q M.L M.B M.test M.inner M.outer M.detect x M.b
    (fun i => by simpa only [eq] using M.matchAt i) M.vanish f
  intro u hu
  have hh : ∀ᶠ t in atTop, ∀ᶠ j in M.k t, f (q (x t j)) ∈ u := h hu
  refine hh.mono ?_
  intro t ht
  haveI := M.live t
  obtain ⟨j,hj⟩ := ht.exists
  simpa only [eq,map_sub] using hj

include M in
theorem MeasuredColumns.part {I : Type} (sep : Separated I V) (c : FinitePart)
    (x : W) (hx : ∀ l : W →ₗ[ℂ] ℂ, c.value (fun t => l (∑ j, a j t • w j)) = l x) :
    O.collision c s = send x := by
  apply sep.detects
  intro i
  rw [nativeWilsonCollision_read]
  exact (equal_part_of_difference c (M.read (sep.eval i))).trans (hx ((sep.eval i).comp send))

#print axioms XuGap.NativeSchwartz.MeasuredColumns
#print axioms XuGap.NativeSchwartz.shellColumn
#print axioms XuGap.NativeSchwartz.MeasuredColumns.read
#print axioms XuGap.NativeSchwartz.MeasuredColumns.part
end XuGap.NativeSchwartz
