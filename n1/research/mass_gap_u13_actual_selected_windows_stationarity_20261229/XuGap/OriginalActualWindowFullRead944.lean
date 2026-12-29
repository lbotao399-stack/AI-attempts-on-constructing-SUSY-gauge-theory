import XuGap.OriginalActualWindowGramSource944

/-! Literal whole selected window columns (10.18) over the full link
roster, and their exact #1589 read restrictions (10.19). All complete
windows must come from the same original geometry. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open scoped Matrix BigOperators
open XuGap.Sprint19
variable {I G R:Type*} [DecidableEq G] [Fintype R]

def actualRealWindowEntry944 (D:Matrix G G ℝ) (O:Finset G) (y:G)
    (hy:y∈O) (x:G):ℝ:=
  if hx:x∈O then (D.submatrix (fun a:O=>a.val) (fun b:O=>b.val))⁻¹ ⟨x,hx⟩ ⟨y,hy⟩ else 0

theorem actualRealWindowEntryEq944 (D:Matrix G G ℝ) (O P:Finset G) (h:O=P)
    (y:G) (hy:y∈O) (hp:y∈P) (x:G):
    actualRealWindowEntry944 D O y hy x=actualRealWindowEntry944 D P y hp x:=by
  subst P
  rfl

def originalActualFullWindow944 (w:Windows I G) (A:Rows G R)
    (O:G→Finset G) (h:∀ y,y∈O y):Matrix G G ℝ:=
  Matrix.of fun x y=>actualRealWindowEntry944 (originalActualFullPrecision944 w A) (O y) y (h y) x

theorem originalActualReadEntry944 (w:Windows I G) (A:Rows G R)
    (O:G→Finset G) (h:∀ y,y∈O y) (hO:∀ i,O (w.loc i)=w.patch i)
    (i:I) (x:G):
    w.entry A i x=originalActualFullWindow944 w A O h x (w.loc i):=by
  change w.entry A i x=actualRealWindowEntry944 _ _ _ _ _
  rw [actualRealWindowEntryEq944 _ _ _ (hO i) (w.loc i) (h _) (w.center i) x]
  unfold Windows.entry actualRealWindowEntry944 Windows.col Windows.origin
  rw [originalActualPrincipalGram944]

theorem originalActualReadCov944 (w:Windows I G) (A:Rows G R)
    (O:G→Finset G) (h:∀ y,y∈O y) (hO:∀ i,O (w.loc i)=w.patch i):
    let Q:=originalActualFullWindow944 w A O h
    w.cov A=((1/2:ℝ) • (Q+Qᴴ)).submatrix w.loc w.loc:=by
  intro Q
  ext i j
  simp only [Windows.cov,Matrix.of_apply,Matrix.submatrix_apply,Matrix.smul_apply,Matrix.add_apply,
    Matrix.conjTranspose_apply,star_trivial,smul_eq_mul]
  rw [originalActualReadEntry944 w A O h hO i (w.loc j),
    originalActualReadEntry944 w A O h hO j (w.loc i)]
  dsimp [Q]
  ring

#print axioms originalActualReadEntry944
#print axioms originalActualReadCov944
end XuGap.MagneticGrid
