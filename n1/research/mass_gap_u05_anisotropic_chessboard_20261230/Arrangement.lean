import StripBound.ChargeShift

/-! Adjacent strips share a physical grid. Their prices may come from different label families. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
variable {n : ℕ} {Y : ℝ}
structure Board (D : Notes tr) (A : Finset Label) (ℓ : ℝ) (i : ℕ) (𝒰 : Ultrafilter ℕ) where
  H : ℕ
  width : Width D.a₀ (tr.side i) ℓ H
  gap : ℝ
  pos : 0 < gap
  settled : Settled D A i 𝒰
  rules : Rules A D.a₀ (tr.side i) D.θ (sizeAt D i 𝒰)

variable {b₀ : Board D A ℓ i 𝒰}

abbrev Ticket := Word × ℝ

def Priced (b₀ : Board D A ℓ i 𝒰) (j : Ticket) : Prop :=
  Slab A (tr.side i) b₀.gap 0 0 ℓ j.1 ∧ 0 < j.2 ∧
    Copies D.θ 0 ℓ (tr.side i) b₀.H (sizeAt D i 𝒰) j.1 j.2

theorem placed (b₀ : Board D A ℓ i 𝒰) {x : List Ticket}
    (p : ∀ j ∈ x, Priced b₀ j) (len : x.length = 2 * b₀.H) :
    Safe A (tr.side i) b₀.gap (stack 0 ℓ (tr.side i) Prod.fst x) ∧
    sizeAt D i 𝒰 (stack 0 ℓ (tr.side i) Prod.fst x) ≤ (x.map Prod.snd).prod := by
  classical
  letI : Fintype {j // j ∈ x} := x.finite_toSet.fintype
  have q (j : {j // j ∈ x}) := p j.val j.property
  have h : x.attach.length = 2 * b₀.H := by rw [List.length_attach,len]
  have e : stack 0 ℓ (tr.side i) Prod.fst x =
      stack 0 ℓ (tr.side i) (fun j : {j // j ∈ x} => j.val.1) x.attach := by
    have h := place_map Prod.fst (fun j : {j // j ∈ x} => j.val) x.attach
      (-(tr.side i/2)) ℓ 0
    have e' : x.attach.map (fun j => j.val) = x := by
      simpa only [id_eq,List.map_id] using (List.attach_map_val (l := x) (f := id))
    rw [e'] at h
    exact h
  rw [e]
  refine ⟨stack_safe b₀.width b₀.pos.le (fun j => (q j).1) h,?_⟩
  refine (strips b₀.rules b₀.width b₀.pos (fun j => (q j).1) (fun j => (q j).2.1)
    (fun j => (q j).2.2) h).trans_eq ?_
  exact congrArg List.prod (List.attach_map_val (l := x) (f := Prod.snd))

def Laid (b₀ : Board D A ℓ i 𝒰) (t : ℝ) (n : ℕ) (w : Word) (Y : ℝ) : Prop :=
  ∀ u, u.Sublist w → ∃ x : List Ticket, x.length = n ∧ (∀ j ∈ x, Priced b₀ j) ∧
    place 0 ℓ Prod.fst t x = u ∧
    (x.map Prod.snd).prod * toll (sizeAt D i 𝒰) w ≤ Y

theorem priced_pos {x : List Ticket} (p : ∀ j ∈ x, Priced b₀ j) :
    0 < (x.map Prod.snd).prod := by
  induction x with
  | nil => simp
  | cons j x ih =>
    exact mul_pos (p j List.mem_cons_self).2.1 (ih fun k hk => p k (List.mem_cons_of_mem _ hk))

theorem Laid.mono (g : Laid b₀ t n w X) (h : X ≤ Y) : Laid b₀ t n w Y := by
  intro u hu
  obtain ⟨x,m,p,r,s⟩ := g u hu
  exact ⟨x,m,p,r,s.trans h⟩

theorem Laid.join (g : Laid b₀ t n u X) (f : Laid b₀ (t+n*ℓ) m v Y) :
    Laid b₀ t (n+m) (u ++ v) (X*Y) := by
  intro w hw
  obtain ⟨u',v',rfl,a,b⟩ := List.sublist_append_iff.mp hw
  obtain ⟨x,hx,p,r,s⟩ := g u' a
  obtain ⟨y,hy,q,r',s'⟩ := f v' b
  refine ⟨x ++ y,by rw [List.length_append,hx,hy],fun j hj =>
    (List.mem_append.mp hj).elim (p j) (q j),?_,?_⟩
  · rw [place_join,hx,r,r']
  rw [List.map_append,List.prod_append,toll_join,mul_mul_mul_comm]
  have h := b₀.rules.pos
  exact mul_le_mul s s' (mul_pos (priced_pos q) (toll_pos h _)).le
    ((mul_pos (priced_pos p) (toll_pos h _)).le.trans s)

#print axioms StripBound.Board
#print axioms StripBound.Ticket
#print axioms StripBound.Priced
#print axioms StripBound.placed
#print axioms StripBound.Laid
#print axioms StripBound.priced_pos
#print axioms StripBound.Laid.mono
#print axioms StripBound.Laid.join

end StripBound
end
