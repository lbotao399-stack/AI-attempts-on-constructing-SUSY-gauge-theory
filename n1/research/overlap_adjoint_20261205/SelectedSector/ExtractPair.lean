import SelectedSector.Subsequence

/-! The same linear extension on a family of ordered readings. There is
no product rule for the extension. Only sums, fixed test vectors
and convergence to a specified complex number are used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {V U I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (R : Extraction)

def Extraction.pair (L : ℕ → U →ₗ[ℂ] V →ₗ[ℂ] I → ℂ) :
    U →ₗ[ℂ] V →ₗ[ℂ] I → ℂ :=
  LinearMap.mk₂ ℂ (fun u v i => R.eval (fun n => L n u v i))
    (by
      intro u x v
      funext i
      simp only [map_add,LinearMap.add_apply,Pi.add_apply]
      exact R.eval.map_add (fun n => L n u v i) (fun n => L n x v i))
    (by
      intro c u v
      funext i
      simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply]
      exact R.eval.map_smul c (fun n => L n u v i))
    (by
      intro u v w
      funext i
      simp only [map_add,Pi.add_apply]
      exact R.eval.map_add (fun n => L n u v i) (fun n => L n u w i))
    (by
      intro c u v
      funext i
      simp only [map_smul,Pi.smul_apply]
      exact R.eval.map_smul c (fun n => L n u v i))

theorem Extraction.pair_read (L : ℕ → U →ₗ[ℂ] V →ₗ[ℂ] I → ℂ) (u : U) (v : V) (i : I) :
    R.pair L u v i = R.eval (fun n => L n u v i) := rfl

theorem Extraction.pair_ward (L : ℕ → U →ₗ[ℂ] V →ₗ[ℂ] I → ℂ)
    {u x y : U} {v w : V} {i k : I}
    (h : ∀ᶠ n in atTop, L n x v i + L n y w i = L n u v k) :
    R.pair L x v i + R.pair L y w i = R.pair L u v k := by
  simp only [pair_read,←map_add]
  apply R.compare
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  rw [Pi.add_apply,hn,sub_self]

theorem Extraction.finite_read {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (Y : ℕ → E) :
    ∃ y : E, ∀ f : E →ₗ[ℂ] ℂ, R.eval (fun n => f (Y n)) = f y := by
  let B := Module.finBasis ℂ E
  refine ⟨∑ i, R.eval (fun n => B.repr (Y n) i) • B i, fun f => ?_⟩
  have e : (fun n => f (Y n)) =
      ∑ i, f (B i) • (fun n => B.repr (Y n) i) := by
    funext n
    rw [Finset.sum_apply]
    conv_lhs => rw [←B.sum_repr (Y n)]
    simp only [map_sum,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem Extraction.pair_fit (L : ℕ → U →ₗ[ℂ] V →ₗ[ℂ] I → ℂ) (p : V →ₗ[ℂ] I → ℂ)
    (u : U) (v : V) (E : Submodule ℂ V) [FiniteDimensional ℂ E] (Y : ℕ → E)
    (h : ∀ i, Tendsto (fun n => L n u v i - p (Y n) i) atTop (𝓝 0)) :
    ∃ y : E, ∀ i, R.pair L u v i = p y i := by
  obtain ⟨y,hy⟩ := R.finite_read Y
  exact ⟨y,fun i => (R.compare (h i)).trans (hy ((LinearMap.proj i).comp (p.comp E.subtype)))⟩

#print axioms XuGap.SelectedSector.Extraction.pair
#print axioms XuGap.SelectedSector.Extraction.pair_read
#print axioms XuGap.SelectedSector.Extraction.pair_ward
#print axioms XuGap.SelectedSector.Extraction.finite_read
#print axioms XuGap.SelectedSector.Extraction.pair_fit
end XuGap.SelectedSector
