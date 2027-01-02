import MayerDerivatives.Product

/-! Take the complex exponential minus one with its literal repeated endpoint monomial. Use a common smooth realization for all values of the Gaussian variable. -/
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
    {A B C D x : ℝ} {f : Config m → ℂ}
    {Γ : Type}
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open PhysicalWindows (Coordinate cell roster radius)
open RatioSupport (uniform start)
open RatioDerivatives (Estimate Small)
open LocalRows (tau tau_nn)
open ColumnWeights (project)
open Matrix MeasureTheory
open scoped ENNReal
variable {l P : ℕ} [NeZero l] [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {β : ℂ} {g K : ℝ} {loc : I ↪ Coordinate (l*m)}
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)

def Mark (N : ℕ) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (D : ℝ) (b : E → ℝ) (F : E → Config m → ℂ) : Prop :=
  Smooth N V h F ∧ ∀ z, Controlled N V h D (b z) (F z)

omit [NeZero m] in
theorem Mark.read {b : E → ℝ} {F : E → Config m → ℂ} (v : Mark N V h D b F) (le : n ≤ N) :
    Continuous (fun z => successive 1 (F z) h V) ∧
    ∀ z, regular 1 (F z) h V ∧ ‖successive 1 (F z) h V‖ ≤ D^n*b z :=
  ⟨v.1.continuous le,fun z => (v.2 z).bound le⟩

def speed (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) (loc : I ↪ Coordinate (l*m))
    (q : RatioLabel (Coordinate (l*m)) I) :=
  cost N*tau P o (project (loc (start q)))

theorem endpoint (e : Estimate N P o V h Y a O β g loc p)
    (hp : ∀ q, 0 ≤ p q) (hs : ∀ q, p q ≤ 1) (i : Γ) :
    Mark N V h (speed N P o loc (lab i)) (actualRatioEnvelope (ratioEndpoints (lab i)) (p (lab i)))
      (fun z Z => selectedRatioMayer (Y Z) O (a Z) β g loc lab i z) := by
  refine ⟨?_,fun z => ?_⟩
  · obtain ⟨F,b,w⟩ := (e (lab i)).1
    let L := ratioEndpoints (lab i)
    let v := fun z : (Fin n → ℝ) × (I → ℝ) => (L.map fun k => Complex.ofRealCLM (z.2 k)).prod
    have cv : ContDiff ℝ N v := by
      unfold v L
      cases lab i <;> simp only [ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
        <;> fun_prop
    refine ⟨_,((w.1.comp contDiff_fst).mul cv).cexp.sub (contDiff_const (c := (1:ℂ))),fun z => ?_⟩
    filter_upwards [b] with y r
    simp only [v,L,Function.comp_apply,r,selectedRatioMayer,ratioExponent,Complex.ofRealCLM_apply]
  unfold actualRatioEnvelope
  rw [actualEndpointQuadratic]
  have b : 0 ≤ ((ratioEndpoints (lab i)).map fun k => (z k)^2).sum := List.sum_nonneg (by
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    positivity)
  exact factor ((e (lab i)).2 z) (hp _) (hs _) (by positivity) tau_nn

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.Mark
#print axioms XuGap.MayerDerivatives.Mark.read
#print axioms XuGap.MayerDerivatives.speed
#print axioms XuGap.MayerDerivatives.endpoint
