import ActualOldNativeCenteredForestCore432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

structure ActualAuxiliaryForestPaths (n:ℕ) [NeZero n] where
  root:Site n→Site n
  route:Site n→List Step
  endpoint:∀x,endSigned (root x) (route x)=x
  rootPath : ∀ x, root x = x → route x = []
  bound:ℕ
  length_bound:∀x,(route x).length≤bound

end
end Step17Source.Occupied.Marked
