import Su2Construction.NetworkStatement
import Su2Construction.Scalar
import Su2Network.Proof

namespace XuGap.Su2Construction

theorem proveNetworkLaw : NetworkLaw where
  rotations := Network.proveRealChartLaw
  coefficients := Network.proveSeriesLaw
  rooted := Network.proveRootedLaw

theorem network_construction : NetworkConstruction :=
  ⟨scalar_construction,proveNetworkLaw⟩

#print axioms network_construction

end XuGap.Su2Construction
