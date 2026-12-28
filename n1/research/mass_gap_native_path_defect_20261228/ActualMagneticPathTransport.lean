import Mathlib
namespace XuGap.ActualMagneticPathTransport
noncomputable section
open scoped BigOperators

variable {P D A : Type*} [AddCommGroup P] [NormedRing A] [NormOneClass A]

/-- Edge transport uses a specified lifted site, not a periodic
endpoint shortcut. -/
def pathTransport (step:D→P) (U:P→D→A) : P→List D→A
  | _,[]=>1
  | x,a::l=>U x a*pathTransport step U (x+step a) l

def displacement (step:D→P) (l:List D) : P := (l.map step).sum

theorem pathTransport_norm (step:D→P) (U:P→D→A) (hU:∀ x a,‖U x a‖≤1)
    (x:P) (l:List D) : ‖pathTransport step U x l‖≤1 := by
  induction l generalizing x with
  | nil=>simp [pathTransport]
  | cons a l ih =>
    rw [pathTransport]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hU x a) (ih _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))

omit [NormOneClass A] in
theorem pathTransport_append (step:D→P) (U:P→D→A) (x:P) (l r:List D) :
    pathTransport step U x (l++r)=pathTransport step U x l*
      pathTransport step U (x+displacement step l) r := by
  induction l generalizing x with
  | nil=>simp [pathTransport,displacement]
  | cons a l ih =>
    simp only [List.cons_append,pathTransport,ih,displacement,List.map_cons,List.sum_cons,add_assoc,mul_assoc]

/-- An actual adjacent plaquette swap at any lifted position in the
path. A common prefix/suffix has norm at most one and cannot enlarge
the local chord defect. -/
theorem pathTransport_swap (step:D→P) (U:P→D→A) (hU:∀ x a,‖U x a‖≤1)
    (δ:ℝ) (hδ:0≤δ)
    (hcorner:∀ x a b,‖U x a * U (x+step a) b-U x b * U (x+step b) a‖≤δ)
    (x:P) (l r:List D) (a b:D) :
    ‖pathTransport step U x (l++a::b::r)-pathTransport step U x (l++b::a::r)‖≤δ := by
  rw [pathTransport_append,pathTransport_append]
  let y := x+displacement step l
  have hy : y+step a+step b=y+step b+step a := by abel
  simp only [pathTransport,←mul_assoc] 
  change ‖pathTransport step U x l*U y a*U (y+step a) b*
      pathTransport step U (y+step a+step b) r -
    pathTransport step U x l*U y b*U (y+step b) a*
      pathTransport step U (y+step b+step a) r‖≤δ
  rw [←hy,mul_assoc (pathTransport step U x l) (U y a) (U (y+step a) b),
    mul_assoc (pathTransport step U x l) (U y b) (U (y+step b) a)]
  rw [←sub_mul,←mul_sub]
  calc
    _ ≤ ‖pathTransport step U x l * (U y a*U (y+step a) b-U y b*U (y+step b) a)‖*
        ‖pathTransport step U (y+step a+step b) r‖ := norm_mul_le _ _
    _ ≤ (1*δ)*1 := by
      apply mul_le_mul _ (pathTransport_norm step U hU _ _) (norm_nonneg _) (by positivity)
      exact (norm_mul_le _ _).trans (mul_le_mul (pathTransport_norm step U hU _ _) (hcorner y a b) (norm_nonneg _) (by norm_num))
    _ = δ := by ring

omit [NormOneClass A] in
theorem pathTransport_cancel (step:D→P) (U:P→D→A) (x:P) (l r:List D) (a b:D)
    (hstep:step a+step b=0) (hcancel:∀ y,U y a*U (y+step a) b=1) :
    pathTransport step U x (l++a::b::r)=pathTransport step U x (l++r) := by
  rw [pathTransport_append,pathTransport_append]
  let y:=x+displacement step l
  change pathTransport step U x l*(U y a*(U (y+step a) b*
    pathTransport step U (y+step a+step b) r)) =
      pathTransport step U x l*pathTransport step U y r
  rw [←mul_assoc (U y a),hcancel,add_assoc,hstep,add_zero,one_mul]

omit [NormOneClass A] in
theorem pathTransport_cons_diff (step:D→P) (U:P→D→A) (hU:∀ x a,‖U x a‖≤1)
    (x:P) (a:D) (l r:List D) :
    ‖pathTransport step U x (a::l)-pathTransport step U x (a::r)‖ ≤
      ‖pathTransport step U (x+step a) l-pathTransport step U (x+step a) r‖ := by
  rw [pathTransport,pathTransport,←mul_sub]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hU x a) (norm_nonneg _)).trans_eq (one_mul _))

theorem pathTransport_move_first (step:D→P) (U:P→D→A) (hU:∀ x a,‖U x a‖≤1)
    (δ:ℝ) (hδ:0≤δ)
    (hcorner:∀ x a b,‖U x a * U (x+step a) b-U x b * U (x+step b) a‖≤δ)
    (x:P) (l r:List D) (a:D) :
    ‖pathTransport step U x (l++a::r)-pathTransport step U x (a::(l++r))‖≤(l.length:ℝ)*δ := by
  induction l generalizing x with
  | nil=>simp
  | cons b l ih =>
    let p := pathTransport step U x (b::(l++a::r))
    let q := pathTransport step U x (b::a::(l++r))
    let v := pathTransport step U x (a::b::(l++r))
    change ‖p-v‖≤_
    have hp : ‖p-q‖≤(l.length:ℝ)*δ :=
      (pathTransport_cons_diff step U hU x b (l++a::r) (a::(l++r))).trans (ih _)
    have hv : ‖q-v‖≤δ := pathTransport_swap step U hU δ hδ hcorner x [] (l++r) b a
    have he : p-v=(p-q)+(q-v) := by abel
    rw [he]
    calc
      _≤‖p-q‖+‖q-v‖:=norm_add_le _ _
      _≤(l.length:ℝ)*δ+δ:=add_le_add hp hv
      _=_:=by simp; ring

private theorem list_mem_split {a:D} {l:List D} (h:a∈l) :
    ∃ p r:List D,l=p++a::r := by
  induction l with
  | nil=>simp at h
  | cons b l ih =>
    rw [List.mem_cons] at h
    rcases h with h|h
    · subst b; exact ⟨[],l,rfl⟩
    · obtain ⟨p,r,hr⟩:=ih h
      exact ⟨b::p,r,by simp [hr]⟩

/-- A genuine permutation of signed lifted steps can be restored by
at most the square of the length in local plaquette swaps. The proof
actually removes one prescribed head at a time, keeping all endpoints. -/
theorem pathTransport_perm (step:D→P) (U:P→D→A) (hU:∀ x a,‖U x a‖≤1)
    (δ:ℝ) (hδ:0≤δ)
    (hcorner:∀ x a b,‖U x a * U (x+step a) b-U x b * U (x+step b) a‖≤δ)
    (x:P) (l r:List D) (h:l.Perm r) :
    ‖pathTransport step U x l-pathTransport step U x r‖≤(r.length:ℝ)^2*δ := by
  induction r generalizing l x with
  | nil =>
    have he : l=[] := List.length_eq_zero_iff.mp h.length_eq
    subst l; simp
  | cons a r ih =>
    have ha : a∈l := (h.mem_iff).mpr (by simp)
    obtain ⟨p,s,he⟩:=list_mem_split ha
    subst l
    have hpr : (p++s).Perm r := List.Perm.cons_inv (List.perm_middle.symm.trans h)
    have hp : ‖pathTransport step U x (p++a::s)-pathTransport step U x (a::(p++s))‖≤(p.length:ℝ)*δ :=
      pathTransport_move_first step U hU δ hδ hcorner x p s a
    have hr : ‖pathTransport step U x (a::(p++s))-pathTransport step U x (a::r)‖≤(r.length:ℝ)^2*δ :=
      (pathTransport_cons_diff step U hU x a (p++s) r).trans (ih _ _ hpr)
    have hlen : p.length≤r.length := by
      have h' := hpr.length_eq
      simp only [List.length_append] at h'
      omega
    have hsplit : pathTransport step U x (p++a::s)-pathTransport step U x (a::r)=
      (pathTransport step U x (p++a::s)-pathTransport step U x (a::(p++s)))+
      (pathTransport step U x (a::(p++s))-pathTransport step U x (a::r)) := by abel
    rw [hsplit]
    calc
      _≤_:=norm_add_le _ _
      _≤(p.length:ℝ)*δ+(r.length:ℝ)^2*δ:=add_le_add hp hr
      _≤(r.length:ℝ)*δ+(r.length:ℝ)^2*δ:=add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hδ) _
      _≤_:=by simp only [List.length_cons,Nat.cast_succ]; nlinarith [mul_nonneg (by positivity : 0≤(r.length:ℝ)+1) hδ]

def cancelSuffix (inv:D→D) (l:List D) : List D :=
  l.flatMap (fun a=>[a,inv a])

omit [NormOneClass A] in
theorem pathTransport_cancel_suffix (step:D→P) (U:P→D→A)
    (inv:D→D) (hstep:∀ a,step a+step (inv a)=0)
    (hcancel:∀ y a,U y a*U (y+step a) (inv a)=1)
    (x:P) (base pairs:List D) :
    pathTransport step U x (base++cancelSuffix inv pairs)=pathTransport step U x base := by
  induction pairs with
  | nil=>simp [cancelSuffix]
  | cons a pairs ih =>
    change pathTransport step U x (base++a::inv a::cancelSuffix inv pairs)=_
    rw [pathTransport_cancel step U x base (cancelSuffix inv pairs) a (inv a) (hstep a) (fun y=>hcancel y a),ih]

/-- Signed path reduction to a common canonical path, allowing all
opposite oriented backtracks at arbitrary pair positions. The
remaining hypothesis is purely a finite list-count identity. -/
theorem pathTransport_reduce (step:D→P) (U:P→D→A) (hU:∀ x a,‖U x a‖≤1)
    (δ:ℝ) (hδ:0≤δ)
    (hcorner:∀ x a b,‖U x a * U (x+step a) b-U x b * U (x+step b) a‖≤δ)
    (inv:D→D) (hstep:∀ a,step a+step (inv a)=0)
    (hcancel:∀ y a,U y a*U (y+step a) (inv a)=1)
    (x:P) (l base pairs:List D) (h:l.Perm (base++cancelSuffix inv pairs)) :
    ‖pathTransport step U x l-pathTransport step U x base‖≤(l.length:ℝ)^2*δ := by
  have he:=pathTransport_perm step U hU δ hδ hcorner x l (base++cancelSuffix inv pairs) h
  rw [pathTransport_cancel_suffix step U inv hstep hcancel x base pairs,←h.length_eq] at he
  exact he

/-- The two actual paths and the common canonical representative are
all that the difference reads. The cancellation proof itself may
use extra plaquettes; these are not evaluation arguments. -/
theorem pathTransport_same_normal (step:D→P) (U:P→D→A) (hU:∀ x a,‖U x a‖≤1)
    (δ:ℝ) (hδ:0≤δ)
    (hcorner:∀ x a b,‖U x a * U (x+step a) b-U x b * U (x+step b) a‖≤δ)
    (inv:D→D) (hstep:∀ a,step a+step (inv a)=0)
    (hcancel:∀ y a,U y a*U (y+step a) (inv a)=1)
    (x:P) (l r base p q:List D)
    (hl:l.Perm (base++cancelSuffix inv p)) (hr:r.Perm (base++cancelSuffix inv q)) :
    ‖pathTransport step U x l-pathTransport step U x r‖≤((l.length:ℝ)^2+(r.length:ℝ)^2)*δ := by
  have h1 := pathTransport_reduce step U hU δ hδ hcorner inv hstep hcancel x l base p hl
  have h2 := pathTransport_reduce step U hU δ hδ hcorner inv hstep hcancel x r base q hr
  have he : pathTransport step U x l-pathTransport step U x r =
      (pathTransport step U x l-pathTransport step U x base) +
      -(pathTransport step U x r-pathTransport step U x base) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (by rw [norm_neg,add_mul]; exact add_le_add h1 h2)

end
end XuGap.ActualMagneticPathTransport

namespace XuGap.ActualMagneticSignedPaths
open XuGap.ActualMagneticPathTransport
open scoped BigOperators
abbrev Step := Fin 4 × Bool
abbrev Site := Fin 4 → ℤ
local instance : BEq Step := instBEqOfDecidableEq

def opposite (a:Step) : Step := (a.1,!a.2)
def stepVector (a:Step) : Site := fun i=>if i=a.1 then if a.2 then 1 else -1 else 0

theorem stepVector_opposite (a:Step) : stepVector a+stepVector (opposite a)=0 := by
  funext i
  rcases a with ⟨k,b⟩
  cases b <;> by_cases h:i=k <;> simp [stepVector,opposite,h]

def axisBlocks (p m:Fin 4→ℕ) : List Step :=
  (List.finRange 4).flatMap (fun i=>List.replicate (p i) (i,true) ++ List.replicate (m i) (i,false))

theorem count_axisBlocks (p m:Fin 4→ℕ) (a:Step) :
    (axisBlocks p m).count a=if a.2 then p a.1 else m a.1 := by
  rcases a with ⟨i,b⟩
  rw [axisBlocks,List.count_flatMap]
  have h (k:Fin 4) : ((List.replicate (p k) (k,true) ++ List.replicate (m k) (k,false)).count (i,b)) =
      if k=i then if b then p i else m i else 0 := by
    rw [List.count_append,List.count_replicate,List.count_replicate]
    cases b <;> by_cases hk:k=i <;> simp [hk]
  rw [show List.finRange 4 = List.ofFn (fun i:Fin 4=>i) from rfl,List.map_ofFn,List.sum_ofFn]
  change ∑ k:Fin 4, ((List.replicate (p k) (k,true) ++ List.replicate (m k) (k,false)).count (i,b)) = _
  simp_rw [h]
  simp

def balance (l:List Step) (i:Fin 4) : ℤ :=
  (l.count (i,true):ℤ) - (l.count (i,false):ℤ)

theorem displacement_balance (l:List Step) (i:Fin 4) :
    displacement stepVector l i=balance l i := by
  induction l with
  | nil=>rfl
  | cons a l ih =>
    rcases a with ⟨k,b⟩
    simp only [displacement,List.map_cons,List.sum_cons,Pi.add_apply] at *
    rw [ih]
    unfold balance stepVector
    rw [List.count_cons,List.count_cons]
    push_cast
    cases b <;> by_cases h:i=k
    all_goals have hk : k=i ↔ i=k := eq_comm
    all_goals simp [h,hk] <;> ring

def canonical (l:List Step) : List Step :=
  axisBlocks (fun i=>l.count (i,true)-l.count (i,false))
    (fun i=>l.count (i,false)-l.count (i,true))

def pairs (l:List Step) : List Step :=
  axisBlocks (fun i=>min (l.count (i,true)) (l.count (i,false))) (fun _=>0)

theorem canonical_eq_of_displacement (l r:List Step)
    (h:displacement stepVector l=displacement stepVector r) : canonical l=canonical r := by
  unfold canonical
  have he (i:Fin 4) : balance l i=balance r i := by
    rw [←displacement_balance,←displacement_balance,h]
  congr 1 <;> funext i
  · have h' := he i
    unfold balance at h'
    omega
  · have h' := he i
    unfold balance at h'
    omega

theorem cancelSuffix_count (l:List Step) (a:Step) :
    (cancelSuffix opposite l).count a = l.count a + l.count (opposite a) := by
  induction l with
  | nil=>rfl
  | cons b l ih =>
    have h : cancelSuffix opposite (b::l) = b::opposite b::cancelSuffix opposite l := rfl
    rw [h,List.count_cons,List.count_cons,ih,List.count_cons,List.count_cons]
    rcases a with ⟨i,s⟩
    rcases b with ⟨k,t⟩
    cases s <;> cases t <;> by_cases hk:k=i <;> simp [opposite,hk] <;> omega

/-- Every genuine lifted signed word is a permutation of its exact
axis-normal form and inverse pairs, with counts given by its four
signed displacement coordinates. -/
theorem canonical_perm (l:List Step) :
    l.Perm (canonical l ++ cancelSuffix opposite (pairs l)) := by
  apply List.perm_iff_count.mpr
  intro a
  rcases a with ⟨i,b⟩
  rw [List.count_append,cancelSuffix_count]
  simp only [canonical,pairs,count_axisBlocks,opposite]
  cases b <;> simp
  omega

variable {A:Type*} [NormedRing A] [NormOneClass A]

/-- Actual same-displacement paths in the four-dimensional signed
lattice. No externally postulated normal form or sorting length is
needed: both lists have their genuine canonical axis path. -/
theorem signed_path_same_displacement (U:Site→Step→A) (hU:∀ x a,‖U x a‖≤1)
    (δ:ℝ) (hδ:0≤δ)
    (hcorner:∀ x a b,‖U x a*U (x+stepVector a) b-U x b*U (x+stepVector b) a‖≤δ)
    (hcancel:∀ y a,U y a*U (y+stepVector a) (opposite a)=1)
    (x:Site) (l r:List Step) (h:displacement stepVector l=displacement stepVector r) :
    ‖pathTransport stepVector U x l-pathTransport stepVector U x r‖≤
      ((l.length:ℝ)^2+(r.length:ℝ)^2)*δ := by
  have hl:=canonical_perm l
  have hr:=canonical_perm r
  rw [←canonical_eq_of_displacement l r h] at hr
  exact pathTransport_same_normal stepVector U hU δ hδ hcorner opposite stepVector_opposite
    hcancel x l r (canonical l) (pairs l) (pairs r) hl hr

theorem opposite_opposite (a:Step) : opposite (opposite a)=a := by rcases a with ⟨i,b⟩; cases b <;> rfl

omit [NormOneClass A] in
/-- The oriented corner holonomy is the actual two-edge route times
the exact reverse route. Multiplication by the second route
restores the first without any off-path value substitution. -/
theorem corner_loop_times_route (U:Site→Step→A)
    (hcancel:∀ y a,U y a*U (y+stepVector a) (opposite a)=1)
    (x:Site) (a b:Step) :
    pathTransport stepVector U x [a,b,opposite a,opposite b] *
      pathTransport stepVector U x [b,a] = pathTransport stepVector U x [a,b] := by
  have hz : displacement stepVector [a,b,opposite a,opposite b]=0 := by
    unfold displacement
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have ha:=stepVector_opposite a
    have hb:=stepVector_opposite b
    calc
      _ = (stepVector a+stepVector (opposite a))+(stepVector b+stepVector (opposite b)) := by abel
      _ = _ := by rw [ha,hb,add_zero]
  have he := pathTransport_append stepVector U x [a,b,opposite a,opposite b] [b,a]
  rw [hz,add_zero] at he
  rw [←he]
  have hc1 : [a,b,opposite a,opposite b]++[b,a] =
      [a,b,opposite a]++opposite b::b::[a] := rfl
  rw [hc1]
  have hstepb:=stepVector_opposite (opposite b)
  rw [opposite_opposite] at hstepb
  have hcanb (y:Site) : U y (opposite b)*U (y+stepVector (opposite b)) b=1 := by
    simpa only [opposite_opposite] using hcancel y (opposite b)
  rw [pathTransport_cancel stepVector U x [a,b,opposite a] [a] (opposite b) b hstepb hcanb]
  have hc2 : [a,b,opposite a]++[a]=[a,b]++opposite a::a::[] := rfl
  rw [hc2]
  have hstepa:=stepVector_opposite (opposite a)
  rw [opposite_opposite] at hstepa
  have hcana (y:Site) : U y (opposite a)*U (y+stepVector (opposite a)) a=1 := by
    simpa only [opposite_opposite] using hcancel y (opposite a)
  rw [pathTransport_cancel stepVector U x [a,b] [] (opposite a) a hstepa hcana]
  rfl

theorem corner_swap_of_loop_chord (U:Site→Step→A) (hU:∀ x a,‖U x a‖≤1)
    (δ:ℝ) (hδ:0≤δ)
    (hcancel:∀ y a,U y a*U (y+stepVector a) (opposite a)=1)
    (hloop:∀ y a b,‖pathTransport stepVector U y [a,b,opposite a,opposite b]-1‖≤δ)
    (x:Site) (a b:Step) :
    ‖U x a*U (x+stepVector a) b-U x b*U (x+stepVector b) a‖≤δ := by
  have h := corner_loop_times_route U hcancel x a b
  have h1 : pathTransport stepVector U x [a,b]=U x a*U (x+stepVector a) b := by simp [pathTransport]
  have h2 : pathTransport stepVector U x [b,a]=U x b*U (x+stepVector b) a := by simp [pathTransport]
  rw [←h1,←h2,←h]
  have he : pathTransport stepVector U x [a,b,opposite a,opposite b]*pathTransport stepVector U x [b,a] - pathTransport stepVector U x [b,a] = (pathTransport stepVector U x [a,b,opposite a,opposite b]-1)*pathTransport stepVector U x [b,a] := by rw [sub_mul,one_mul]
  rw [he]
  exact (norm_mul_le _ _).trans ((mul_le_mul (hloop x a b) (pathTransport_norm stepVector U hU _ _) (norm_nonneg _) hδ).trans_eq (mul_one _))

/-- Actual plaquette chord alone pays the complete same-endpoint
comparison of lifted native paths. Applies to adjoint transports,
where the physical fundamental chord is at most doubled. -/
theorem native_signed_path_chord (U:Site→Step→A) (hU:∀ x a,‖U x a‖≤1)
    (δ:ℝ) (hδ:0≤δ)
    (hcancel:∀ y a,U y a*U (y+stepVector a) (opposite a)=1)
    (hloop:∀ y a b,‖pathTransport stepVector U y [a,b,opposite a,opposite b]-1‖≤δ)
    (x:Site) (l r:List Step) (h:displacement stepVector l=displacement stepVector r) :
    ‖pathTransport stepVector U x l-pathTransport stepVector U x r‖≤
      ((l.length:ℝ)^2+(r.length:ℝ)^2)*δ :=
  signed_path_same_displacement U hU δ hδ (corner_swap_of_loop_chord U hU δ hδ hcancel hloop) hcancel x l r h

end XuGap.ActualMagneticSignedPaths

#print axioms XuGap.ActualMagneticPathTransport.pathTransport_norm
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_append
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_swap
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_cancel
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_cons_diff
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_move_first
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_perm
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_cancel_suffix
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_reduce
#print axioms XuGap.ActualMagneticPathTransport.pathTransport_same_normal
#print axioms XuGap.ActualMagneticSignedPaths.stepVector_opposite
#print axioms XuGap.ActualMagneticSignedPaths.count_axisBlocks
#print axioms XuGap.ActualMagneticSignedPaths.displacement_balance
#print axioms XuGap.ActualMagneticSignedPaths.canonical_eq_of_displacement
#print axioms XuGap.ActualMagneticSignedPaths.cancelSuffix_count
#print axioms XuGap.ActualMagneticSignedPaths.canonical_perm
#print axioms XuGap.ActualMagneticSignedPaths.signed_path_same_displacement
#print axioms XuGap.ActualMagneticSignedPaths.opposite_opposite
#print axioms XuGap.ActualMagneticSignedPaths.corner_loop_times_route
#print axioms XuGap.ActualMagneticSignedPaths.corner_swap_of_loop_chord
#print axioms XuGap.ActualMagneticSignedPaths.native_signed_path_chord
