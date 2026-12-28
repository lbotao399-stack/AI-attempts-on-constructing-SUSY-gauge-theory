import XuGap.ActualNativeFinitePath
namespace XuGap.ActualNativePathPerturb
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeFinitePath
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport

variable {A:Type*} [NormedRing A] [NormOneClass A]

/-- The same actual ordered signed path on two fields: first path
moment controls linkwise perturbation, no seam or path change. -/
theorem gridPath_perturb (n:ℕ) (U V:Site n→Step→A)
    (hU:∀ x a,‖U x a‖≤1) (hV:∀ x a,‖V x a‖≤1)
    (ε:ℝ) (_hε:0≤ε) (hUV:∀ x a,‖U x a-V x a‖≤ε)
    (x:Site n) (l:List Step):
    ‖gridPath n U x l-gridPath n V x l‖≤(l.length:ℝ)*ε:=by
  induction l generalizing x with
  | nil=>simp [gridPath]
  | cons a l ih=>
    let y:=torusShift n x (stepVector a)
    let p:=gridPath n U y l
    let v:=gridPath n V y l
    change ‖U x a*p-V x a*v‖≤((l.length+1:ℕ):ℝ)*ε
    rw [show U x a*p-V x a*v=(U x a-V x a)*p+V x a*(p-v) by rw [sub_mul,mul_sub];abel]
    have hp:‖p‖≤1:=gridPath_norm n U hU y l
    have hv:‖V x a‖≤1:=hV x a
    calc
      _≤‖(U x a-V x a)*p‖+‖V x a*(p-v)‖:=norm_add_le _ _
      _≤‖U x a-V x a‖*‖p‖+‖V x a‖*‖p-v‖:=add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _≤ε+(l.length:ℝ)*ε:=add_le_add
        ((mul_le_of_le_one_right (norm_nonneg _) hp).trans (hUV x a))
        ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (ih y))
      _=_:=by push_cast;ring

theorem gridPath_plaquette_perturb (n:ℕ) (U V:Site n→Step→A)
    (hU:∀ x a,‖U x a‖≤1) (hV:∀ x a,‖V x a‖≤1)
    (ε δ:ℝ) (hε:0≤ε) (hUV:∀ x a,‖U x a-V x a‖≤ε)
    (hloop:∀ x a b,‖gridPath n U x [a,b,opposite a,opposite b]-1‖≤δ)
    (x:Site n) (a b:Step):
    ‖gridPath n V x [a,b,opposite a,opposite b]-1‖≤δ+4*ε:=by
  let l:List Step:=[a,b,opposite a,opposite b]
  have h:=gridPath_perturb n U V hU hV ε hε hUV x l
  change ‖gridPath n V x l-1‖≤_
  rw [show gridPath n V x l-1=(gridPath n V x l-gridPath n U x l)+(gridPath n U x l-1) by abel]
  have h':‖gridPath n V x l-gridPath n U x l‖≤4*ε:=by
    rw [norm_sub_rev]
    simpa [l] using h
  exact (norm_add_le _ _).trans (by linarith [hloop x a b])


end
end XuGap.ActualNativePathPerturb
#print axioms XuGap.ActualNativePathPerturb.gridPath_perturb
#print axioms XuGap.ActualNativePathPerturb.gridPath_plaquette_perturb
