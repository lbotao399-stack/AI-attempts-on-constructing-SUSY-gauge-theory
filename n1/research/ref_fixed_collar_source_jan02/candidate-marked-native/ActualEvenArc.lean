import ActualEvenWrayRaw
import YM.CF.Muse.Sail
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.SameTag
open YM.CF.Py YM.CF.Scree.EvenSource
open Scree Ione
open RG
structure ArcEven {N:Side}(X:GramM N)(V t z d:ℝ):Prop where
 v0: EvenIncX primeU X.F X.p V t
 v1: EvenIncX primeU X.slip X.p V z
 v2: EvenDark primeU X.K X.p V d
end YM.CF.Py.SameTag
