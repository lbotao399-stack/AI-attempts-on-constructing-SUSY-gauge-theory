import MayerDerivatives.Scalar

/-! Adjoin the true Gaussian coordinates as extra variables. The marked directions have zero Gaussian part, so the ordered derivative at fixed coordinates is continuous in them. -/
namespace XuGap.MayerDerivatives
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (ordered slots regular successive)
open RatioDerivatives (Controlled)
open Filter Topology
open scoped ContDiff
variable {m n N : ℕ} {h : Fin n → Link m → Fin 3 → ℝ} {V : Config m}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D x P : ℝ} {f : Config m → ℂ}
    {Γ : Type}

def Smooth (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (F : E → Config m → ℂ) : Prop :=
  ∃ G : (Fin n → ℝ) × E → ℂ, ContDiff ℝ N G ∧
    ∀ z, ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), G (w,z) = F z (ordered (slots h) V 1 w)

theorem Smooth.continuous {F : E → Config m → ℂ} (s : Smooth N V h F) (le : n ≤ N) :
    Continuous (fun z => successive 1 (F z) h V) := by
  obtain ⟨G,c,a⟩ := s
  let v : Fin n → (Fin n → ℝ) × E := fun i => (Pi.single i 1,0)
  have eq (z : E) : successive 1 (F z) h V = iteratedFDeriv ℝ n G (0,z) v := by
    refine (OrderedLinks.chain v (c.of_le (by exact_mod_cast le)) ?_).2
    filter_upwards [a z] with w hw
    have e : ((0,z) : (Fin n → ℝ) × E) + ∑ i, w i • v i = (w,z) := by
      ext
      · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,v,zero_add,OrderedLinks.expansion]
      simp [v,Prod.snd_sum]
    rw [e,hw,OrderedLinks.flow_eq]
  simp_rw [eq]
  have a := c.continuous_iteratedFDeriv (m:=n) (by exact_mod_cast le)
  exact (a.comp (continuous_const.prodMk continuous_id)).eval_const v

theorem Smooth.product (s : Finset Γ) (f : Γ → E → Config m → ℂ)
    (u : ∀ i ∈ s, Smooth N V h (f i)) :
    Smooth N V h (fun z Z => ∏ i ∈ s, f i z Z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,contDiff_const,fun z => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G,c,r⟩ := u i (Finset.mem_insert_self _ _)
    obtain ⟨H,d,t⟩ := ih fun j hj => u j (Finset.mem_insert_of_mem hj)
    refine ⟨_,c.mul d,fun z => ?_⟩
    filter_upwards [r z,t z] with w e f
    rw [Finset.prod_insert hi,e,f]

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.Smooth
#print axioms XuGap.MayerDerivatives.Smooth.continuous
#print axioms XuGap.MayerDerivatives.Smooth.product
