import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Original Functional §4 Eq.(7) actual A lattice null approximation
V_N→V, same P centered read and whole differentiated equation row.
Every selected separated spectator has its own fixed read. -/
namespace XuGap
open Filter Topology
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem originalPNullMovingRead944 (read:ℕ→E→ₗ[ℂ]ℂ) (p:E→ₗ[ℂ]ℂ)
    (hp:∀ x,Tendsto (fun n=>read n x) atTop (𝓝 (p x)))
    (v:ℕ→E) (V:E) (hv:Tendsto v atTop (𝓝 V))
    (R G m W:ℕ→ℂ)
    (hrow:∀ n,read n (v n)=R n-(G n-m n*W n))
    (hR:Tendsto R atTop (𝓝 0))
    (hG:Tendsto (fun n=>G n-m n*W n) atTop (𝓝 0)):
    p V=0:=by
  let b:=Module.finBasis ℂ E
  have hr (l:E→ₗ[ℂ]ℂ) (x:E):
      l x=∑ i,b.repr x i*l (b i):=by
    conv_lhs => rw [←b.sum_repr x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
  have hc(i:Fin (Module.finrank ℂ E)):
      Tendsto (fun n=>b.repr (v n) i) atTop (𝓝 (b.repr V i)):=by
    exact ((b.coord i).continuous_of_finiteDimensional.tendsto V).comp hv
  have hh:Tendsto (fun n=>read n (v n)) atTop (𝓝 (p V)):=by
    have he:(fun n=>read n (v n))=(fun n=>∑ i,b.repr (v n) i*read n (b i)):=funext fun n=>hr (read n) (v n)
    rw [he,hr p V]
    exact tendsto_finset_sum _ fun i _=>(hc i).mul (hp (b i))
  have hz:Tendsto (fun n=>read n (v n)) atTop (𝓝 0):=by
    have h:=hR.sub hG
    simpa [hrow] using h
  exact tendsto_nhds_unique hh hz

theorem originalPNullQuotient944 (N:Submodule ℂ E)
    (read:ℕ→E→ₗ[ℂ]ℂ) (p:E→ₗ[ℂ]ℂ)
    (hp:∀ x,Tendsto (fun n=>read n x) atTop (𝓝 (p x)))
    (hsource:∀ V∈N,∃ v:ℕ→E,∃ R G m W:ℕ→ℂ,
      Tendsto v atTop (𝓝 V)∧
      (∀ n,read n (v n)=R n-(G n-m n*W n))∧
      Tendsto R atTop (𝓝 0)∧
      Tendsto (fun n=>G n-m n*W n) atTop (𝓝 0)):
    ∃ q:(E⧸N)→ₗ[ℂ]ℂ, q.comp N.mkQ=p:=by
  have hker:N≤LinearMap.ker p:=by
    intro V hV
    obtain ⟨v,R,G,m,W,hv,hr,hR,hG⟩:=hsource V hV
    exact originalPNullMovingRead944 read p hp v V hv R G m W hr hR hG
  refine ⟨N.liftQ p hker,?_⟩
  ext V
  rfl

#print axioms originalPNullMovingRead944
#print axioms originalPNullQuotient944
end
end XuGap
