import EbGClaim
import FdContactSeq

/-! Every pair lies in a positive slice. Its value is independent of the
slice because adjacent consistency can be iterated towards all finer widths. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction ChiralValues OsReflection
open WordShift SlabTransfer SlabCoefficients SlabTrace
namespace SlabGluing
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {A : ℕ → SpatialKernel T I}

theorem double (r : Retreat C) (n : ℕ) (i : I) :
    C (step (n+1)) (C (step (n+1)) i) = C (step n) i := by
  rw [r.1,step_double]

theorem refine_pair (r : Retreat C) (a : Adjacent C A) {n m : ℕ} (e : n ≤ m) (j i : I) :
    ∃ u v, C (step m) u = C (step n) j ∧ C (step m) v = C (step n) i ∧
      ∀ V g, A m V g u v = A n V g j i := by
  induction e with
  | refl => exact ⟨j,i,rfl,rfl,fun _ _ => rfl⟩
  | @step m _ ih =>
    obtain ⟨u,v,x,y,p⟩ := ih
    exact ⟨C (step (m+1)) u,C (step (m+1)) v,(double r m u).trans x,
      (double r m v).trans y,fun V g => (a m V g u v).trans (p V g)⟩

theorem agree (r : Retreat C) (k : ∀ n, Function.Injective (C (step n))) (a : Adjacent C A)
    {n m : ℕ} {j i u v : I} (p : C (step n) j = C (step m) u)
    (q : C (step n) i = C (step m) v) (V : T.L) (g : SpaceTest) :
    A n V g j i = A m V g u v := by
  obtain ⟨x,y,b,c,d⟩ := refine_pair r a (le_max_left n m) j i
  obtain ⟨z,w,l,t,f⟩ := refine_pair r a (le_max_right n m) u v
  have h : x = z := k _ (b.trans (p.trans l.symm))
  have e : y = w := k _ (c.trans (q.trans t.symm))
  rw [← d,← f,h,e]

theorem unique (r : Retreat C) {J K : SpatialKernel T I} (j : Joins C A J) (k : Joins C A K) :
    J = K := by
  refine LinearMap.ext₂ fun V g => funext fun x => funext fun y => ?_
  obtain ⟨n,a,b,rfl,rfl⟩ := simultaneous_retreat r x y
  exact (j n V g a b).trans (k n V g a b).symm

theorem glue : GlueClaim := by
  intro T I C A r k
  constructor
  · intro a
    choose n x y hx hy using simultaneous_retreat r
    let J : SpatialKernel T I := LinearMap.mk₂ ℂ
      (fun V g j i => A (n j i) V g (x j i) (y j i))
      (by intro U V g;funext j i;simp only [map_add,LinearMap.add_apply,Pi.add_apply])
      (by intro c V g;funext j i;simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply])
      (by intro V g h;funext j i;simp only [map_add,Pi.add_apply])
      (by intro c V g;funext j i;simp only [map_smul,Pi.smul_apply])
    have z : Joins C A J := by
      intro m V g j i
      exact agree r k a (hx (C (step m) j) (C (step m) i))
        (hy (C (step m) j) (C (step m) i)) V g
    exact ⟨J,z,fun K p => unique r p z⟩
  · rintro ⟨J,b,_⟩ n V g j i
    rw [← b,← b,double r,double r]

#print axioms SlabGluing.double
#print axioms SlabGluing.refine_pair
#print axioms SlabGluing.agree
#print axioms SlabGluing.unique
#print axioms SlabGluing.glue
end SlabGluing
