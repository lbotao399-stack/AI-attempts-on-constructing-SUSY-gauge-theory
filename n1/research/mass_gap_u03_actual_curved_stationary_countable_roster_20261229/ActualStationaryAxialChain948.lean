import XuGap.ActualMagneticPathTransport

/-! Literal lifted signed paths in the free abelian edge chain.
Every same-endpoint difference is a finite sum of actual oriented
corner circulations. The roster depends only on geometry, not on
any fitted gauge field; exact before evaluating the Lie color. -/
noncomputable section
namespace XuGap.ActualStationaryAxialChain948
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open scoped BigOperators
abbrev Link := Site × Fin 4
abbrev Chain := Link →₀ ℤ

def edge (x : Site) (s : Step) : Chain :=
  if s.2 then Finsupp.single (x,s.1) 1 else -Finsupp.single (x+stepVector s,s.1) 1

theorem edge_reverse (x : Site) (s : Step) : edge (x+stepVector s) (opposite s) = -edge x s := by
  have h : x+stepVector s+stepVector (opposite s)=x := by
    rw [add_assoc,stepVector_opposite,add_zero]
  rcases s with ⟨i,b⟩
  cases b <;> simp [opposite] at h <;> simp [edge,opposite,h]

def path : Site → List Step → Chain
  | _,[]=>0
  | x,s::p=>edge x s+path (x+stepVector s) p

theorem path_append (x : Site) (p q : List Step) :
    path x (p++q)=path x p+path (x+displacement stepVector p) q := by
  induction p generalizing x with
  | nil=>simp [path,displacement]
  | cons a p ih=>simp only [List.cons_append,path,ih,displacement,List.map_cons,List.sum_cons,add_assoc]

structure Corner where
  site : Site
  a : Step
  b : Step
  sign : Bool

def Corner.read (c : Corner) : Chain :=
  let v := edge c.site c.a+edge (c.site+stepVector c.a) c.b-
    edge c.site c.b-edge (c.site+stepVector c.b) c.a
  if c.sign then v else -v

def Corner.flip (c : Corner) : Corner := {c with sign:=!c.sign}

theorem flip_read (c : Corner) : c.flip.read = -c.read := by
  cases c with
  | mk x a b s=>cases s <;> simp [Corner.read,Corner.flip]

def CornerList.read (p : List Corner) := (p.map Corner.read).sum

theorem read_append (p q : List Corner) : CornerList.read (p++q)=CornerList.read p+CornerList.read q := by
  simp [CornerList.read,List.map_append,List.sum_append]

theorem read_flip (p : List Corner) : CornerList.read (p.map Corner.flip)= -CornerList.read p := by
  induction p with
  | nil=>simp [CornerList.read]
  | cons c p ih=>simp [CornerList.read,List.map_cons,List.sum_cons,flip_read] at ih ⊢; rw [ih]; abel

def reachable (x y : Site) (N : ℕ) := ∃ p : List Step, p.length≤N ∧ y=x+displacement stepVector p

theorem reachable_mono {x y : Site} {N M : ℕ} (h : reachable x y N) (hle : N≤M) : reachable x y M := by
  obtain ⟨p,hl,he⟩:=h
  exact ⟨p,hl.trans hle,he⟩

theorem reachable_cons {x y : Site} {N : ℕ} (s : Step) (h : reachable (x+stepVector s) y N) :
    reachable x y (N+1) := by
  obtain ⟨p,hl,he⟩:=h
  refine ⟨s::p,by simp only [List.length_cons]; omega,?_⟩
  simpa [displacement,add_assoc] using he

theorem reachable_self (x : Site) (N : ℕ) : reachable x x N := ⟨[],by simp,by simp [displacement]⟩

theorem move_first (x : Site) (l r : List Step) (a : Step) :
    ∃ p : List Corner, CornerList.read p=path x (l++a::r)-path x (a::(l++r)) ∧
      p.length≤l.length ∧ ∀ c∈p, reachable x c.site l.length := by
  induction l generalizing x with
  | nil=>exact ⟨[],by simp [CornerList.read],by simp,by simp⟩
  | cons b l ih=>
    obtain ⟨p,hp,hlen,hsite⟩:=ih (x+stepVector b)
    let c : Corner := ⟨x,b,a,true⟩
    refine ⟨p++[c],?_,by simp; omega,?_⟩
    · have hxy : x+stepVector b+stepVector a=x+stepVector a+stepVector b := by abel
      rw [read_append,hp]
      simp [CornerList.read,Corner.read,c,path,hxy]
      abel
    · intro e he
      rw [List.mem_append] at he
      rcases he with he|he
      · exact reachable_cons b (hsite e he)
      · have : e=c := by simpa using he
        subst e
        exact reachable_self x _

private theorem split_mem {a:Step} {l:List Step} (h:a∈l) : ∃ p r:List Step,l=p++a::r := by
  induction l with
  | nil=>simp at h
  | cons b l ih=>
    rw [List.mem_cons] at h
    rcases h with h|h
    · subst b; exact ⟨[],l,rfl⟩
    · obtain ⟨p,r,hr⟩:=ih h
      exact ⟨b::p,r,by simp [hr]⟩

theorem perm_corners (x : Site) (l r : List Step) (h : l.Perm r) :
    ∃ p : List Corner, CornerList.read p=path x l-path x r ∧
      p.length≤r.length^2 ∧ ∀ c∈p, reachable x c.site r.length := by
  induction r generalizing l x with
  | nil=>
    have he : l=[] := List.length_eq_zero_iff.mp h.length_eq
    subst l
    exact ⟨[],by simp [CornerList.read],by simp,by simp⟩
  | cons a r ih=>
    have ha : a∈l := h.mem_iff.mpr (by simp)
    obtain ⟨l,s,he⟩:=split_mem ha
    subst he
    have hpr : (l++s).Perm r := List.Perm.cons_inv (List.perm_middle.symm.trans h)
    obtain ⟨p,hp,pl,ps⟩:=move_first x l s a
    obtain ⟨q,hq,ql,qs⟩:=ih (x+stepVector a) (l++s) hpr
    have ll : l.length≤r.length := by
      have := hpr.length_eq
      simp only [List.length_append] at this
      omega
    refine ⟨p++q,?_,?_,?_⟩
    · rw [read_append,hp,hq]
      simp only [path]
      abel
    · simp only [List.length_append,List.length_cons]
      nlinarith only [pl,ql,ll]
    · intro e he
      rw [List.mem_append] at he
      rcases he with he|he
      · apply reachable_mono (ps e he)
        simp only [List.length_cons]
        omega
      · exact reachable_cons a (qs e he)

theorem cancel_suffix (x : Site) (base pairs : List Step) :
    path x (base++cancelSuffix opposite pairs)=path x base := by
  induction pairs with
  | nil=>simp [cancelSuffix]
  | cons a p ih=>
    change path x (base++a::opposite a::cancelSuffix opposite p)=_
    rw [path_append,path,path,edge_reverse,add_assoc (x+displacement stepVector base),stepVector_opposite,add_zero]
    rw [add_neg_cancel_left]
    rw [←path_append,ih]

theorem same_endpoint_corners (x : Site) (l r : List Step)
    (h : displacement stepVector l=displacement stepVector r) :
    ∃ p : List Corner, CornerList.read p=path x l-path x r ∧
      p.length≤l.length^2+r.length^2 ∧ ∀ c∈p, reachable x c.site (max l.length r.length) := by
  have hl:=canonical_perm l
  have hr:=canonical_perm r
  rw [←canonical_eq_of_displacement l r h] at hr
  obtain ⟨p,hp,pl,ps⟩:=perm_corners x _ _ hl
  obtain ⟨q,hq,ql,qs⟩:=perm_corners x _ _ hr
  rw [cancel_suffix] at hp hq
  rw [←hl.length_eq] at pl ps
  rw [←hr.length_eq] at ql qs
  refine ⟨p++q.map Corner.flip,?_,?_,?_⟩
  · rw [read_append,read_flip,hp,hq]; abel
  · simp only [List.length_append,List.length_map]; omega
  · intro c hc
    rw [List.mem_append] at hc
    rcases hc with hc|hc
    · exact reachable_mono (ps c hc) (le_max_left _ _)
    · obtain ⟨e,he,rfl⟩:=List.mem_map.mp hc
      exact reachable_mono (qs e he) (le_max_right _ _)

end XuGap.ActualStationaryAxialChain948
end

#print axioms XuGap.ActualStationaryAxialChain948.edge_reverse
#print axioms XuGap.ActualStationaryAxialChain948.path_append
#print axioms XuGap.ActualStationaryAxialChain948.move_first
#print axioms XuGap.ActualStationaryAxialChain948.perm_corners
#print axioms XuGap.ActualStationaryAxialChain948.same_endpoint_corners
