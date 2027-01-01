import OriginalActualCompleteNeumannPath948
import OriginalActualCompleteContinuedPath948
import OriginalActualThreeListArgumentMatrices948
import Mathlib.Tactic

/-! Literal three-list physical path argument generator. The raw
creation path has the true Pplus*J order; the inherited complement is
its genuine separately grouped path source; comparison canonical
identity has one zero-length occurrence. Stacking is a disjoint
physical slot union, not a numerical matrix-absolute replacement. -/
namespace OriginalActualThreeListPhysicalPaths851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix
noncomputable section
variable {l m n:Type}

def zeroPath : PathMatrix l n where
  Path _ _ := PEmpty
  finite _ _ := inferInstance
  coef _ _ p := PEmpty.elim p
  weight _ _ p := PEmpty.elim p
  weight_nonneg _ _ p := PEmpty.elim p

theorem zeroPath_signed : signed (zeroPath : PathMatrix l n)=0:=by
  ext i j; simp [signed,zeroPath]

theorem zeroPath_price : absPrice (zeroPath : PathMatrix l n)=0:=by
  ext i j; simp [absPrice,zeroPath]

theorem zeroPathBoth [Fintype l][Fintype n]:PathBoth (zeroPath : PathMatrix l n) 0:=by
  constructor
  · intro i; rw [zeroPath_price]; simp
  · intro j; rw [absPrice_transposePath,zeroPath_price]; simp

def colPath (A:PathMatrix l m)(B:PathMatrix l n):PathMatrix l (Sum m n) where
  Path i := Sum.rec (A.Path i) (B.Path i)
  finite i j := by cases j with | inl j => exact A.finite i j | inr j => exact B.finite i j
  coef i j := by cases j with | inl j => exact A.coef i j | inr j => exact B.coef i j
  weight i j := by cases j with | inl j => exact A.weight i j | inr j => exact B.weight i j
  weight_nonneg i j := by cases j with | inl j => exact A.weight_nonneg i j | inr j => exact B.weight_nonneg i j

def rowPath (A:PathMatrix m l)(B:PathMatrix n l):PathMatrix (Sum m n) l:=
  transposePath (colPath (transposePath A) (transposePath B))

theorem colPath_signed (A:PathMatrix l m)(B:PathMatrix l n):
    signed (colPath A B)=Matrix.fromCols (signed A) (signed B):=by
  ext i j; cases j <;> rfl

theorem colPath_price (A:PathMatrix l m)(B:PathMatrix l n):
    absPrice (colPath A B)=Matrix.fromCols (absPrice A) (absPrice B):=by
  ext i j; cases j <;> rfl

theorem rowPath_signed (A:PathMatrix m l)(B:PathMatrix n l):
    signed (rowPath A B)=Matrix.fromRows (signed A) (signed B):=by
  ext i j; cases i <;> rfl

theorem colPathBoth [Fintype l][Fintype m][Fintype n](A:PathMatrix l m)(B:PathMatrix l n)(a b:ℝ)
    (ha0:0≤a)(hb0:0≤b)(ha:PathBoth A a)(hb:PathBoth B b):PathBoth (colPath A B) (a+b):=by
  constructor
  · intro i
    rw [colPath_price,Fintype.sum_sum_type]
    simp only [Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr]
    exact add_le_add (ha.1 i) (hb.1 i)
  · intro j
    rw [absPrice_transposePath,colPath_price]
    cases j with
    | inl k => simpa only [absPrice_transposePath,Matrix.transpose_apply,Matrix.fromCols_apply_inl] using (ha.2 k).trans (le_add_of_nonneg_right hb0)
    | inr k => simpa only [absPrice_transposePath,Matrix.transpose_apply,Matrix.fromCols_apply_inr] using (hb.2 k).trans (le_add_of_nonneg_left ha0)

theorem rowPathBoth [Fintype l][Fintype m][Fintype n](A:PathMatrix m l)(B:PathMatrix n l)(a b:ℝ)
    (ha0:0≤a)(hb0:0≤b)(ha:PathBoth A a)(hb:PathBoth B b):PathBoth (rowPath A B) (a+b):=
  pathBoth_transpose _ _ (colPathBoth _ _ a b ha0 hb0 (pathBoth_transpose _ _ ha) (pathBoth_transpose _ _ hb))

def adjPath (A:PathMatrix l n):PathMatrix n l where
  Path j i := A.Path i j
  finite j i := A.finite i j
  coef j i p := star (A.coef i j p)
  weight j i := A.weight i j
  weight_nonneg j i := A.weight_nonneg i j

theorem adjPath_signed (A:PathMatrix l n): signed (adjPath A)=(signed A).conjTranspose:=by
  ext j i
  exact (map_sum (starAddEquiv : ℂ ≃+ ℂ) _ _).symm

theorem adjPath_price (A:PathMatrix l n): absPrice (adjPath A)=(absPrice A)ᵀ:=by
  ext j i
  simp only [adjPath,absPrice,Matrix.transpose_apply,norm_star]
  rfl

theorem adjPathBoth [Fintype l][Fintype n](A:PathMatrix l n)(a:ℝ)(ha:PathBoth A a):PathBoth (adjPath A) a:=by
  constructor
  · intro j; rw [adjPath_price]; exact ha.2 j
  · intro i; rw [absPrice_transposePath,adjPath_price,Matrix.transpose_transpose]; exact ha.1 i

variable {f:Type}[Fintype f][DecidableEq f]

def actualCreationPath (Pplus J Pc:PathMatrix f f):PathMatrix f (ActualSlots f):=
  colPath (transposePath (mulPath Pplus J))
    (colPath (colPath Pc zeroPath) (colPath unitPath zeroPath))

def actualRemovalPath (Pminus P:PathMatrix f f):PathMatrix (ActualSlots f) f:=
  rowPath Pminus (rowPath (rowPath zeroPath (adjPath P)) (rowPath zeroPath unitPath))

theorem actualCreationPath_signed (Pplus J P Pc:PathMatrix f f)(hPc:signed Pc=1-signed P):
    signed (actualCreationPath Pplus J Pc)=actualCreation (signed Pplus) (signed J) (signed P):=by
  simp only [actualCreationPath,colPath_signed,signed_transposePath,signed_mulPath,zeroPath_signed,unitPath_signed,hPc,
    actualCreation,rawCreation,inheritedCreation,comparisonCreation]

omit [Fintype f] in
theorem actualRemovalPath_signed (Pminus P:PathMatrix f f):
    signed (actualRemovalPath Pminus P)=actualRemoval (signed Pminus) (signed P):=by
  simp only [actualRemovalPath,rowPath_signed,adjPath_signed,zeroPath_signed,unitPath_signed,
    actualRemoval,rawRemoval,inheritedRemoval,comparisonRemoval]

theorem actualCreationPathBoth (Pplus J Pc:PathMatrix f f)(rp sj p:ℝ)(hrp:0≤rp)(hsj:0≤sj)(hp:0≤p)
    (hPplus:PathBoth Pplus rp)(hJ:PathBoth J sj)(hPc:PathBoth Pc p):
    PathBoth (actualCreationPath Pplus J Pc) (rp*sj+(p+1)):=by
  have h1:=pathBoth_transpose _ _ (pathBoth_mul _ _ rp sj hrp hsj hPplus hJ)
  have h2:=colPathBoth Pc (zeroPath : PathMatrix f f) p 0 hp le_rfl hPc zeroPathBoth
  have h3:=colPathBoth (unitPath : PathMatrix f f) (zeroPath : PathMatrix f f) 1 0 zero_le_one le_rfl unitPathBoth zeroPathBoth
  rw [add_zero] at h2 h3
  exact colPathBoth _ _ (rp*sj) (p+1) (mul_nonneg hrp hsj) (by positivity) h1
    (colPathBoth _ _ p 1 hp zero_le_one h2 h3)

theorem actualRemovalPathBoth (Pminus P:PathMatrix f f)(rm p:ℝ)(hrm:0≤rm)(hp:0≤p)
    (hPminus:PathBoth Pminus rm)(hP:PathBoth P p):PathBoth (actualRemovalPath Pminus P) (rm+(p+1)):=by
  have h2:=rowPathBoth (zeroPath : PathMatrix f f) (adjPath P) 0 p le_rfl hp zeroPathBoth (adjPathBoth P p hP)
  have h3:=rowPathBoth (zeroPath : PathMatrix f f) (unitPath : PathMatrix f f) 0 1 le_rfl zero_le_one zeroPathBoth unitPathBoth
  rw [zero_add] at h2 h3
  exact rowPathBoth _ _ rm (p+1) hrm (by positivity) hPminus (rowPathBoth _ _ p 1 hp zero_le_one h2 h3)

end
end OriginalActualThreeListPhysicalPaths851
#print axioms OriginalActualThreeListPhysicalPaths851.actualCreationPath_signed
#print axioms OriginalActualThreeListPhysicalPaths851.actualRemovalPath_signed
#print axioms OriginalActualThreeListPhysicalPaths851.actualCreationPathBoth
#print axioms OriginalActualThreeListPhysicalPaths851.actualRemovalPathBoth
