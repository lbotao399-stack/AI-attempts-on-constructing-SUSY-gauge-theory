import XuGap.ActualNativeAxisOrder
namespace XuGap.ActualNativeFinitePath
noncomputable section
open scoped BigOperators
open XuGap.ActualMagneticPathTransport XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights

variable {A:Type*} [NormedRing A] [NormOneClass A]

def gridPath (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A):
    ActualNativeTorusWeight.Site n→List Step→A
  | _,[]=>1
  | x,a::l=>U x a*gridPath n U (torusShift n x (stepVector a)) l

omit [NormOneClass A] in
theorem gridPath_lift (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (z:Index) (l:List Step):
    gridPath n U (torusShift n x z) l=
      pathTransport stepVector (fun y a=>U (torusShift n x y) a) z l:=by
  induction l generalizing z with
  | nil=>rfl
  | cons a l ih=>simp only [gridPath,pathTransport,torusShift_add,ih]

theorem gridPath_norm (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (hU:∀ x a,‖U x a‖≤1) (x:ActualNativeTorusWeight.Site n) (l:List Step):
    ‖gridPath n U x l‖≤1:=by
  have h:=pathTransport_norm stepVector (fun z a=>U (torusShift n x z) a)
    (fun z a=>hU _ _) 0 l
  rw [←gridPath_lift,torusShift_zero] at h
  exact h

omit [NormOneClass A] in
theorem gridPath_append (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (x:ActualNativeTorusWeight.Site n) (l r:List Step):
    gridPath n U x (l++r)=gridPath n U x l*gridPath n U
      (torusShift n x (displacement stepVector l)) r:=by
  have h:=pathTransport_append stepVector (fun z a=>U (torusShift n x z) a) 0 l r
  simpa only [←gridPath_lift,torusShift_zero,zero_add] using h

theorem gridPath_same_displacement (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (hU:∀ x a,‖U x a‖≤1) (δ:ℝ) (hδ:0≤δ)
    (hcancel:∀ x a,U x a*U (torusShift n x (stepVector a)) (opposite a)=1)
    (hloop:∀ x a b,‖gridPath n U x [a,b,opposite a,opposite b]-1‖≤δ)
    (x:ActualNativeTorusWeight.Site n) (l r:List Step)
    (h:displacement stepVector l=displacement stepVector r):
    ‖gridPath n U x l-gridPath n U x r‖≤((l.length:ℝ)^2+(r.length:ℝ)^2)*δ:=by
  have hc:∀z a,U (torusShift n x z) a*U (torusShift n x (z+stepVector a)) (opposite a)=1:=by
    intro z a
    rw [←torusShift_add]
    exact hcancel _ _
  have hl:∀z a b,‖pathTransport stepVector (fun y a=>U (torusShift n x y) a) z [a,b,opposite a,opposite b]-1‖≤δ:=by
    intro z a b
    rw [←gridPath_lift]
    exact hloop _ _ _
  have hh:=native_signed_path_chord (fun z a=>U (torusShift n x z) a)
    (fun z a=>hU _ _) δ hδ hc hl 0 l r h
  simpa only [←gridPath_lift,torusShift_zero] using hh

omit [NormOneClass A] in
theorem displacement_reverse_opposite (l:List Step):
    displacement stepVector (l.reverse.map opposite)= -(displacement stepVector l):=by
  induction l with
  | nil=>simp [displacement]
  | cons a l ih=>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,displacement_append,ih]
    have h:stepVector (opposite a)= -stepVector a:=eq_neg_of_add_eq_zero_left (by rw [add_comm];exact stepVector_opposite a)
    simp [displacement,h,neg_add,add_comm]

variable [StarRing A]
omit [NormOneClass A] in
theorem gridPath_star_reverse (n:ℕ) (U:ActualNativeTorusWeight.Site n→Step→A)
    (hstar:∀ x a,star (U x a)=U (torusShift n x (stepVector a)) (opposite a))
    (x:ActualNativeTorusWeight.Site n) (l:List Step):
    star (gridPath n U x l)=gridPath n U (torusShift n x (displacement stepVector l)) (l.reverse.map opposite):=by
  induction l generalizing x with
  | nil=>simp [gridPath,displacement,torusShift_zero]
  | cons a l ih=>
    simp only [gridPath,star_mul,ih,hstar,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      gridPath_append,displacement_reverse_opposite]
    have hd:displacement stepVector (a::l)=stepVector a+displacement stepVector l:=by simp [displacement]
    rw [hd,torusShift_add,torusShift_add]
    simp [add_assoc]

end
end XuGap.ActualNativeFinitePath
#print axioms XuGap.ActualNativeFinitePath.gridPath_lift
#print axioms XuGap.ActualNativeFinitePath.gridPath_norm
#print axioms XuGap.ActualNativeFinitePath.gridPath_append
#print axioms XuGap.ActualNativeFinitePath.gridPath_same_displacement
#print axioms XuGap.ActualNativeFinitePath.displacement_reverse_opposite
#print axioms XuGap.ActualNativeFinitePath.gridPath_star_reverse
