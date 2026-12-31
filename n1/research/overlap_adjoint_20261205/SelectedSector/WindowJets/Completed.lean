import WindowJets.Anchors

/-! The complete identity supplement costs at most one. The upper spectral bound follows from row and column prices on the same Gram. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

open Sprint19 ActualSelectedGramWindowBinding851 ActualFullGramEnergy851 WickJets
variable {F : Type} [Fintype F] (W : Windows I G) {V : E → Rows G F}
    {J : F → G → ℝ} {a : F → G} {T H N : ℝ}

variable (p : RowsAt K u t D V J T) (b : Prices d ρ a J H N) (g : Geometry d) (hr : 0 ≤ ρ)


include b g hr in
theorem Prices.completed :
    Bounds d ρ (gramWeight J) (1+N*H) := by
  have z (i j) : 0 ≤ gramWeight J i j := by
    refine add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (b.nn _ _) (b.nn _ _)) ?_
    split <;> norm_num
  have e (i j) : gramWeight J i j = gramWeight J j i := by
    simp only [gramWeight,show i=j ↔ j=i from eq_comm,mul_comm (J _ i)]
  refine ⟨z,add_nonneg zero_le_one (mul_nonneg b.hc b.hr),b.line g hr,?_⟩
  intro j
  simpa only [e j,g.symm j] using b.line g hr j

omit [Fintype I] [DecidableEq I] in
include p b g hr in
theorem RowsAt.upper :
    ((1+N*H)•(1 : Matrix G G ℝ)-fullSelectedGram W (V u)).PosSemidef := by
  have cap := dominated (A := fullSelectedGram W (V u)) g hr (b.completed g hr)
    (fun x y => cost (f := fun w => fullSelectedGram W (V w) x y) (p.gram W x y).plain)
  exact (actualSymmetricRowColBounds _ _ (fullGramHermitian W (V u)) cap.1 cap.2).1

omit [Fintype I] [DecidableEq I] in
include p b g in
theorem RowsAt.family (hp : 0 < ρ) (hm : 0 < m) (le : m < 1+N*H)
    (lower : (fullSelectedGram W (V u)-m•(1 : Matrix G G ℝ)).PosSemidef)
    (global : ∀ w, (fullSelectedGram W (V w)).PosDef) :
    Family K u t (D+D) d ρ m (1+N*H) (1+N*H) (fun w => fullSelectedGram W (V w))
      (gramWeight J) :=
  ⟨⟨g,hp,hm,le,(b.completed g hp.le).cost⟩,global,lower,p.upper W b g hp.le,
    p.ht,p.lt,add_nonneg p.hd p.hd,b.completed g hp.le,p.gram W⟩

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Prices.completed
#print axioms XuGap.WindowJets.RowsAt.upper
#print axioms XuGap.WindowJets.RowsAt.family
