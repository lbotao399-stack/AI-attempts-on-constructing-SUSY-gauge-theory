import PrbInterpolate
import PrbOdd

/-!
# Scalar evaluations separate the commuting variables independently of the odd ones
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

variable {ι : Type}

theorem ev_central (u : U) (v : Sup U W) : v * ev u = ev u * v := by
  induction v using FreeModel.ind with
  | c r => exact Algebra.commutes _ _
  | e x => exact ev_ev _ _
  | o w => exact (ev_od _ _).symm
  | m x y hx hy => rw [mul_assoc,hy,← mul_assoc,hx,mul_assoc]
  | a x y hx hy => rw [add_mul,mul_add,hx,hy]

def centralVars (b : Basis ι ℂ U) : MvPolynomial ι ℂ →ₐ[ℂ] Sup U W :=
  (Subalgebra.center ℂ (Sup U W)).val.comp
    (MvPolynomial.aeval (fun i => ⟨ev (b i),Subalgebra.mem_center_iff.mpr (ev_central _)⟩))

theorem centralVars_comm (b : Basis ι ℂ U) (p : MvPolynomial ι ℂ) (x : Sup U W) :
    x * centralVars b p = centralVars b p * x := by
  let g : ι → Subalgebra.center ℂ (Sup U W) :=
    fun i => ⟨ev (b i),Subalgebra.mem_center_iff.mpr (ev_central _)⟩
  exact Subalgebra.mem_center_iff.mp (MvPolynomial.aeval g p).property x

def family (b : Basis ι ℂ U) (x : Sup U W) : TestPair ι (Sup U W) :=
  (x,fun f => scalarSub (b.constr ℂ f) x)

theorem family_ev (b : Basis ι ℂ U) (u : U) : family b (ev u : Sup U W) ∈
    expansions (centralVars b) := by
  let p : U →ₗ[ℂ] MvPolynomial ι ℂ := b.constr ℂ MvPolynomial.X
  have h : (centralVars (W := W) b).toLinearMap.comp p = ev := by
    apply b.ext
    intro i
    simp [centralVars,p]
  have e (f : ι → ℂ) : (MvPolynomial.aeval f).toLinearMap.comp p = b.constr ℂ f := by
    apply b.ext
    intro i
    simp [p]
  have a : family b (ev u : Sup U W) = combine (centralVars b) (p u) 1 := by
    apply Prod.ext
    · change ev u = centralVars b (p u) * 1
      rw [mul_one]
      exact (DFunLike.congr_fun h u).symm
    · funext f
      change scalarSub (b.constr ℂ f) (ev u) = MvPolynomial.eval f (p u) • (1 : Sup U W)
      rw [← e]
      simp [scalarSub,Algebra.smul_def]
      rfl
  rw [a]
  exact combine_mem _ _

theorem family_mem (b : Basis ι ℂ U) (x : Sup U W) : family b x ∈ expansions (centralVars b) := by
  induction x using FreeModel.ind with
  | c r => simpa [family] using (expands_const (ρ := centralVars b) (algebraMap ℂ (Sup U W) r))
  | e u => exact family_ev b u
  | o w => simpa [family,scalarSub] using (expands_const (ρ := centralVars b) (od w : Sup U W))
  | m x y hx hy =>
    have a : family b (x*y) = family b x * family b y := by
      apply Prod.ext
      · rfl
      · funext f; exact map_mul _ _ _
    rw [a]
    exact expands_mul (centralVars_comm b) hx hy
  | a x y hx hy =>
    have a : family b (x+y) = family b x + family b y := by
      apply Prod.ext
      · rfl
      · funext f; exact map_add _ _ _
    rw [a]
    exact add_mem hx hy

theorem super_separate (x : Sup U W)
    (h : ∀ (m : ℕ) (f : Module.Dual ℂ U) (g : W →ₗ[ℂ] Fin m → ℂ), superRead f g x = 0) :
    x = 0 := by
  obtain ⟨m,g,l,a⟩ := finite_odd x
  let b := Module.Free.chooseBasis ℂ U
  refine interpolate (family_mem b x) (fun f => ?_)
  change scalarSub (b.constr ℂ f) x = 0
  rw [← a,h,map_zero]

#print axioms LinearJets.ev_central
#print axioms LinearJets.centralVars
#print axioms LinearJets.centralVars_comm
#print axioms LinearJets.family
#print axioms LinearJets.family_ev
#print axioms LinearJets.family_mem
#print axioms LinearJets.super_separate
end LinearJets
