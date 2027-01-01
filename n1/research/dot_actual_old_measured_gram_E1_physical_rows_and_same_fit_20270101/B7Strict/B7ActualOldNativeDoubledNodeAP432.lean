import XuGap.ActualFiniteSU2OverlapU01

/-! Exact old native Fin coordinate odd-node compression and seam product.
The later physical site equivalence maps this to the author's Cube.node. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]

def oddNode (x : Fin n) : Fin (2*n) :=
  ⟨2*x.val+1,by have := x.isLt; omega⟩

theorem oddNode_inj : Function.Injective (oddNode (n:=n)) := by
  intro x y h
  apply Fin.ext
  have h0 := congrArg Fin.val h
  change 2*x.val+1=2*y.val+1 at h0
  omega

theorem oddNode_next (x:Fin n) :
    oddNode (x+1)=oddNode x+1+1 := by
  apply Fin.ext
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hx := x.isLt
  have hn2 : 2≤n := Nat.AtLeastTwo.prop
  simp only [oddNode,Fin.val_add,Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1<n),Nat.mod_eq_of_lt (by omega : 1<2*n)]
  by_cases h : x.val+1=n
  · rw [h,Nat.mod_self]
    have h1 : 2*x.val+1+1=2*n := by omega
    rw [h1,Nat.mod_self]
    simp [Nat.mod_eq_of_lt (by omega : 1<2*n)]
  · have h1 : x.val+1<n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : 2*x.val+1+1<2*n := by omega
    have h3 : 2*x.val+1+1+1<2*n := by omega
    rw [Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3]
    omega

def siteNode (x: Site n) : Site (2*n) :=
  (oddNode x.1,oddNode x.2.1,oddNode x.2.2.1,oddNode x.2.2.2)

theorem siteNode_injective : Function.Injective (siteNode (n:=n)) := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  apply Prod.ext (oddNode_inj (congrArg Prod.fst h))
  apply Prod.ext (oddNode_inj (congrArg (fun x=>x.2.1) h))
  exact Prod.ext (oddNode_inj (congrArg (fun x=>x.2.2.1) h))
    (oddNode_inj (congrArg (fun x=>x.2.2.2) h))

theorem siteNode_advance (x:Site n) (a:Fin 4) :
    siteNode (advance x a)=advance (advance (siteNode x) a) a := by
  rcases x with ⟨a0,a1,a2,a3⟩
  fin_cases a <;> simp [advance,siteNode,oddNode_next]

theorem oddNode_seam_first (x:Fin n) :
    (oddNode x).val+1=2*n ↔ x.val+1=n := by
  change 2*x.val+1+1=2*n ↔ x.val+1=n
  omega

theorem oddNode_seam_second (x:Fin n) :
    (oddNode x+1).val+1≠2*n := by
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hx := x.isLt
  have hn2 : 2≤n := Nat.AtLeastTwo.prop
  simp only [oddNode,Fin.val_add,Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1<2*n)]
  by_cases h:x.val+1=n
  · have hh:2*x.val+1+1=2*n := by omega
    rw [hh,Nat.mod_self]
    omega
  · have hh:2*x.val+1+1<2*n := by omega
    rw [Nat.mod_eq_of_lt hh]
    omega

theorem siteNode_AP (x:Site n) (a:Fin 4) :
    spinSeam (siteNode x) a * spinSeam (advance (siteNode x) a) a =
      spinSeam x a := by
  rcases x with ⟨x0,x1,x2,x3⟩
  fin_cases a <;>
    simp [spinSeam,siteNode,coord,advance,oddNode_seam_first,oddNode_seam_second]
end B7ActualOldNativeDoubledNode
