import SourceWeights.Ell

/-! Actual transported entries of (10.15) for every selected row. The affine term is small at every order and the response has the extra small factor from order one. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

open AxialCopies (Geometry Terms Admitted Bonds Squares entries)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential rows oriented)
variable {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r₀ w : ℝ} {h i : H}
    {e : Link m} {q q' : Plaquette (l*m)} {c : Fin 3} {j : Fin 2}
    {X : E → Data H (l*m) m} {Z : ℝ}

variable [Fintype H] (bnd : LocalRows.Bounds N a live X P o t D A B)
    (sq : Squares a M)
    (take : (i,Sum.inl (q,j,c)) ∈ parents live (potential a.read))
    (target : q' = q ∨ q' ∈ a.target i q)

variable {paths : H → Plaquette (l*m) → Plaquette (l*m) → List (Lift (l*m))}
    (tr : Ell a paths cut ρ Z) (agree : ∀ v, (X v).ell = ell paths cut (left L V t v))

def transportRate (N P : ℕ) (W D : ℝ) := rotation N*linkRate N W+D*2^P

include hd hw in
theorem transportRate_nn (N P : ℕ) : 0 ≤ transportRate N P W D :=
  add_nonneg (mul_nonneg (zero_le_one.trans (rotation_one N)) (linkRate_nn hw))
    (mul_nonneg hd (by positivity))

include hw le hρ bnd sq take tr agree in
theorem transported_source :
    priced N (0:E) (transportRate N P W D*tau P o (faceSite a i q))
      (charge N P ρ * (3*Z) * (t*B))
      (fun v => ∑ q', ∑ u, (X v).ell i q c q' u * (X v).k i q' u) := by
  simp only [agree]
  exact Row.vector bnd.pos.le bnd.small (linkRate_nn hw) (projection l m)
    (copies bnd.pos.le bnd.small hw le l N V) hρ
    (mul_nonneg bnd.rate (by positivity)) (mul_nonneg bnd.pos.le (zero_le_one.trans bnd.affine))
    (tr.flat i q) c (F := fun p j v => (X v).k i p j)
    fun p e u => target_source bnd sq take (Or.inr (tr.keep i q p e)) u

include hw le hρ bnd sq take tr agree in
theorem transported_linear (z : Coordinate (l*m)) :
    marked N (0:E) t (transportRate N P W D*tau P o (faceSite a i q))
      (charge N P ρ * (3*Z) * (A * Real.exp (ρ*2)) *
        Real.exp (-ρ*dist (faceSite a i q) (cell l m (center l) z.1.1)))
      (fun v => ∑ q', ∑ u, (X v).ell i q c q' u * (X v).d i q' u z) := by
  simp only [agree]
  exact Row.response bnd.pos.le bnd.small (linkRate_nn hw) (projection l m)
    (copies bnd.pos.le bnd.small hw le l N V) hρ
    (mul_nonneg bnd.rate (by positivity)) (zero_le_one.trans bnd.linear)
    (tr.flat i q) c (F := fun p j v => (X v).d i p j z) (W := 2)
    (w := cell l m (center l) z.1.1)
    (fun p e u => target_linear bnd sq take (Or.inr (tr.keep i q p e)) u z)
    fun _ _ u => target_zero bnd sq z u

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.transportRate
#print axioms XuGap.SourceWeights.transportRate_nn
#print axioms XuGap.SourceWeights.transported_source
#print axioms XuGap.SourceWeights.transported_linear
