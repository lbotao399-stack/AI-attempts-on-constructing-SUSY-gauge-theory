import XuGap.NativeReflectedBandVector947
import XuGap.ActualMagneticPathTransport
namespace XuGap.NativeReflectedPath947
noncomputable section
open XuGap.ActualMagneticPathTransport XuGap.ActualMagneticSignedPaths
open XuGap.NativeReflectedBandVector947

def reflStep (a:Step):Step:=if a.1=2 then opposite a else a

theorem reflStep_vector (a:Step):stepVector (reflStep a)=reflAlias (stepVector a):=by
  rcases a with ⟨i,b⟩
  funext j
  cases b <;> by_cases hi:i=2 <;> by_cases hj:j=2 <;> by_cases hji:j=i <;>
    simp_all [reflStep,opposite,stepVector,reflAlias]

theorem reflAlias_add (x y:Site):reflAlias (x+y)=reflAlias x+reflAlias y:=by
  funext i
  by_cases h:i=2 <;> simp [reflAlias,h,neg_add,add_comm]

theorem reflStep_involution (a:Step):reflStep (reflStep a)=a:=by
  rcases a with ⟨i,b⟩
  cases b <;> by_cases h:i=2 <;> simp [reflStep,opposite,h]

/-- Exact reflection of the complete true signed path, retaining all
lifted vertices and path order. No commuting transport product or
periodic endpoint shortcut occurs. -/
theorem reflected_path {A:Type*} [NormedRing A]
    (U:Site→Step→A) (x:Site) (l:List Step):
    pathTransport stepVector (fun y a=>U (reflAlias y) (reflStep a)) x l=
      pathTransport stepVector U (reflAlias x) (l.map reflStep):=by
  induction l generalizing x with
  | nil=>rfl
  | cons a l ih =>
    simp only [pathTransport,List.map_cons,ih,reflAlias_add,←reflStep_vector]

theorem reflected_displacement (l:List Step):
    displacement stepVector (l.map reflStep)=reflAlias (displacement stepVector l):=by
  induction l with
  | nil=>funext i;by_cases h:i=2 <;> simp [displacement,reflAlias,h]
  | cons a l ih =>
    simp only [List.map_cons,displacement,List.sum_cons,reflAlias_add,reflStep_vector]
    exact congrArg (fun z=>reflAlias (stepVector a)+z) ih

end
end XuGap.NativeReflectedPath947
#print axioms XuGap.NativeReflectedPath947.reflStep_vector
#print axioms XuGap.NativeReflectedPath947.reflAlias_add
#print axioms XuGap.NativeReflectedPath947.reflStep_involution
#print axioms XuGap.NativeReflectedPath947.reflected_path
#print axioms XuGap.NativeReflectedPath947.reflected_displacement
