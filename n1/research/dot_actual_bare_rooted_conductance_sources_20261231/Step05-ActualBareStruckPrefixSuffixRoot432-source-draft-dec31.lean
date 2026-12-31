import Step05ActualBareSingleMIDStruckRowRoot432
import Mathlib.Tactic

/-! Exact finite prefix/suffix root price on the real SpinSite roster.
A route sum is the positive kernel product over actual ordered
spin-site intermediates (the terminal-active original bare power
labels). It is used only after the complete original path grammar
and true single stored-link struck-factor witness. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {N:ℕ+}

abbrev ActualBarePositiveKernel432 (N:ℕ+):=SpinSite N→SpinSite N→ℝ

def actualBarePositiveRoute432 : List (ActualBarePositiveKernel432 N)→ActualBarePositiveKernel432 N
  | [],i,j=>if i=j then 1 else 0
  | A::l,i,j=>∑m:SpinSite N,A i m*actualBarePositiveRoute432 l m j

def actualBarePositiveKernelBound432
    (A:ActualBarePositiveKernel432 N)(b:ℝ):Prop:=
  0≤b ∧ (∀i j,0≤A i j) ∧
    (∀i,∑j,A i j≤b) ∧ (∀j,∑i,A i j≤b)

theorem actualBarePositiveRouteBound432
    (l:List (ActualBarePositiveKernel432 N×ℝ))
    (h:∀p∈l,actualBarePositiveKernelBound432 p.1 p.2):
    actualBarePositiveKernelBound432 (actualBarePositiveRoute432 (l.map Prod.fst))
      (l.map Prod.snd).prod:=by
  classical
  induction l with
  | nil=>
    refine ⟨by simp,?_,?_,?_⟩
    · intro i j;simp only [List.map_nil,actualBarePositiveRoute432];split <;> norm_num
    · intro i;simp [actualBarePositiveRoute432,Finset.sum_ite_eq]
    · intro j;simp [actualBarePositiveRoute432,Finset.sum_ite_eq']
  | cons p l ih=>
    have hp:=h p (by simp)
    have hl:=ih (fun z hz=>h z (by simp [hz]))
    let B:=actualBarePositiveRoute432 (l.map Prod.fst)
    let b:ℝ:=(l.map Prod.snd).prod
    refine ⟨mul_nonneg hp.1 hl.1,?_,?_,?_⟩
    · intro i j
      exact Finset.sum_nonneg (fun m _=>mul_nonneg (hp.2.1 i m) (hl.2.1 m j))
    · intro i
      change ∑j:SpinSite N,∑m:SpinSite N,p.1 i m*B m j≤p.2*b
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum]
      calc
        _≤∑m:SpinSite N,p.1 i m*b:=Finset.sum_le_sum
          (fun m _=>mul_le_mul_of_nonneg_left (hl.2.2.1 m) (hp.2.1 i m))
        _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hp.2.2.1 i) hl.1
    · intro j
      change ∑i:SpinSite N,∑m:SpinSite N,p.1 i m*B m j≤p.2*b
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul]
      calc
        _≤∑m:SpinSite N,p.2*B m j:=Finset.sum_le_sum
          (fun m _=>mul_le_mul_of_nonneg_right (hp.2.2.2 m) (hl.2.1 m j))
        _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hl.2.2.2 j) hp.1

def actualBareStruckAnchorPrice432
    (P D Q:ActualBarePositiveKernel432 N)(S:Finset (SpinSite N)):ℝ:=
  ∑x∈S,
    ((∑i:SpinSite N,P i x)*(∑y:SpinSite N,D x y*(∑j:SpinSite N,Q y j)))+
    ((∑j:SpinSite N,Q x j)*(∑y:SpinSite N,(∑i:SpinSite N,P i y)*D y x))

theorem actualBareStruckAnchorPriceCap432
    (P D Q:ActualBarePositiveKernel432 N)(p d q:ℝ)
    (hP:actualBarePositiveKernelBound432 P p)
    (hD:actualBarePositiveKernelBound432 D d)
    (hQ:actualBarePositiveKernelBound432 Q q)
    (S:Finset (SpinSite N)):
    actualBareStruckAnchorPrice432 P D Q S≤2*(S.card:ℝ)*p*d*q:=by
  classical
  unfold actualBareStruckAnchorPrice432
  have h1:∀x:SpinSite N,∑y:SpinSite N,D x y*(∑j:SpinSite N,Q y j)≤d*q:=by
    intro x
    calc
      _≤∑y:SpinSite N,D x y*q:=Finset.sum_le_sum
        (fun y _=>mul_le_mul_of_nonneg_left (hQ.2.2.1 y) (hD.2.1 x y))
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hD.2.2.1 x) hQ.1
  have h2:∀x:SpinSite N,∑y:SpinSite N,(∑i:SpinSite N,P i y)*D y x≤p*d:=by
    intro x
    calc
      _≤∑y:SpinSite N,p*D y x:=Finset.sum_le_sum
        (fun y _=>mul_le_mul_of_nonneg_right (hP.2.2.2 y) (hD.2.1 y x))
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hD.2.2.2 x) hP.1
  calc
    _≤∑x∈S,p*(d*q)+q*(p*d):=Finset.sum_le_sum fun x _=>add_le_add
      (mul_le_mul (hP.2.2.2 x) (h1 x)
        (Finset.sum_nonneg (fun y _=>mul_nonneg (hD.2.1 x y)
          (Finset.sum_nonneg (fun j _=>hQ.2.1 y j)))) hP.1)
      (mul_le_mul (hQ.2.2.1 x) (h2 x)
        (Finset.sum_nonneg (fun y _=>mul_nonneg (Finset.sum_nonneg (fun i _=>hP.2.1 i y))
          (hD.2.1 y x))) hQ.1)
    _=_:=by simp;ring

/-- The actual true stored e anchor set contains all spin copies
of the actual torus site ball. Its cardinality never depends on
total lattice volume. -/
def actualBareMIDStruckAnchorSet432 (e:ActualMidStoredLink432 N)(rad:ℕ):
    Finset (SpinSite N):=
  (actualSiteBall (rad+2) e.1).product Finset.univ

theorem actualBareMIDStruckAnchorSetCard432 (e:ActualMidStoredLink432 N)(rad:ℕ):
    (actualBareMIDStruckAnchorSet432 e rad).card≤4*(2*rad+5)^4:=by
  unfold actualBareMIDStruckAnchorSet432
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  have h:=ballCard (rad+2) e.1
  exact (Nat.mul_le_mul_right 4 h).trans_eq (by congr 2;omega)

theorem actualBareStruckRootFiniteBound432
    (l r:List (ActualBarePositiveKernel432 N×ℝ))
    (D:ActualBarePositiveKernel432 N)(d:ℝ)
    (hl:∀p∈l,actualBarePositiveKernelBound432 p.1 p.2)
    (hr:∀p∈r,actualBarePositiveKernelBound432 p.1 p.2)
    (hD:actualBarePositiveKernelBound432 D d)
    (e:ActualMidStoredLink432 N)(rad:ℕ):
    actualBareStruckAnchorPrice432 (actualBarePositiveRoute432 (l.map Prod.fst)) D
      (actualBarePositiveRoute432 (r.map Prod.fst)) (actualBareMIDStruckAnchorSet432 e rad)≤
      8*((2*rad+5:ℕ):ℝ)^4*(l.map Prod.snd).prod*d*(r.map Prod.snd).prod:=by
  have hP:=actualBarePositiveRouteBound432 l hl
  have hQ:=actualBarePositiveRouteBound432 r hr
  have h:=actualBareStruckAnchorPriceCap432 _ D _ _ d _ hP hD hQ
    (actualBareMIDStruckAnchorSet432 e rad)
  have hc:((actualBareMIDStruckAnchorSet432 e rad).card:ℝ)≤4*((2*rad+5:ℕ):ℝ)^4:=by
    exact_mod_cast (actualBareMIDStruckAnchorSetCard432 e rad)
  apply h.trans
  gcongr
  nlinarith only [hc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareStruckRootFiniteBound432
