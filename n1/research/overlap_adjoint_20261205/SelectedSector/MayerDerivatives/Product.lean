import MayerDerivatives.Continuity

/-! Multiply local representatives before taking any derivative. The rate sums over selected factors, including the empty product. -/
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

theorem factor (u : Controlled N V h D (x^2*P) f)
    (hx : 0 ≤ x) (small : x ≤ 1) (hp : 0 ≤ P) (hd : 0 ≤ D) :
    Controlled N V h (cost N*D) (x*Real.exp (2*x*P)) (fun Z => Complex.exp (f Z)-1) := by
  obtain ⟨_,e,b⟩ := u
  refine ⟨_,?_,scalar hx small hp hd b⟩
  filter_upwards [e] with w r
  simp only [r,Function.comp_apply]

theorem product (s : Finset Γ) (f : Γ → Config m → ℂ) (b p : Γ → ℝ)
    (u : ∀ i ∈ s, Controlled N V h (b i) (p i) (f i)) :
    Controlled N V h (∑ i ∈ s, b i) (∏ i ∈ s, p i) (fun Z => ∏ i ∈ s, f i Z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact ⟨fun _ => 1,EventuallyEq.rfl,by simpa only [norm_one] using WickJets.constant N (0 : Fin n → ℝ) (1:ℂ)⟩
  | @insert i s hi ih =>
    obtain ⟨_,e,a⟩ := u i (Finset.mem_insert_self _ _)
    obtain ⟨_,r,d⟩ := ih fun j hj => u j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    refine ⟨_,?_,a.mul d⟩
    filter_upwards [e,r] with w ew rw'
    simp only [ew,rw',Function.comp_apply,Finset.prod_insert hi]

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.factor
#print axioms XuGap.MayerDerivatives.product
