# R163: substituting the smoother positive representative in ordinary heat

D06 Issue #300, PR #303, Renko6626. ChatGPT GPT-6 Astra neutral_dual163
(argument) and native root (integration). Input
3fc82f91f059173cc1fcc51cd60450feedb2cc88, frozen
496b64b7c802cf87e13431a8b22630ea45a352a2. Compare the two actual normalized
positive clipped laws \(\mu_c,\mu_*\), not any Gaussian or originally
signed conditional law. Same homogeneous inner mass, even equal all-AP.
Use [one_link_jets163.md](one_link_jets163.md), R134
clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 §3, and
R157 relative_dense_heat157.md c20b65dc98efb3ad37268d173e7770dd4aedcece §3.

Let \(\varepsilon_N=d_{\rm TV}(\mu_c,\mu_*)\) (superpolynomial).
A fixed mask induces disintegrations of both laws by the **same** true
held links \(Y\). Write \(\mu_c^Y,\mu_*^Y\) for the held distributions
and \(P_c(\cdot\mid Y),P_*(\cdot\mid Y)\) for the exact normalized kernels.
Taking the distribution with marginal \(\mu_c^Y\) and kernel \(P_*\) as
intermediate gives
\[
 \int d_{\rm TV}(P_c(\cdot\mid y),P_*(\cdot\mid y))\,d\mu_c^Y(y)
 \le \varepsilon_N+d_{\rm TV}(\mu_c^Y,\mu_*^Y)\le 2\varepsilon_N .
\]
All conditional laws can be given by continuous compact fiber densities;
with common Haar these total variations are exactly one half the
integrals of the absolute density differences. This is an *averaged*
bound, not a uniform comparison on frozen exceptional exteriors.

Run the actual unmarked heat \(e^{-t(I-\bar P)}\) as a rate-one Poisson
sequence with independent masks from the same geometrical distribution
(here either the dense one or any fixed common trimmed chart). Start the
two chains in a maximal coupling of their stationary laws. Until their
first disagreement, use the same clocks and masks and maximally couple
their conditional compact draws, formed from the common part of the two
densities. At an attempted update bound the failure probability by averaging
the one-step failure over the first chain at that step, without conditioning
on previous successes. Given the clock count, that first chain is
stationary under each marginal kernel, so the union bound plus mean count
\(t\) gives \(d_{\rm TV}\) between the two joint endpoint laws at most
\((1+2t)\varepsilon_N\). This proof does not compare heat semigroups in
global operator norm or imply joint stationarity with a common law.

The two normalized centered mode functions have the R134 all-field cap
\(\|q_{c,p}\|_\infty+\|q_{*,p}\|_\infty\le CN^2\) and differ in \(L^1\)
against either marginal by a superpolynomial quantity. Indeed their
scalar marks agree up to superpolynomial error on the original native
good event, their means agree by the same law and mark comparison, and
the bad event has superpolynomial probability in both laws. Summing a
site roster with factors \(N^{-2}\) costs only a fixed power of \(N\).
Changing the endpoints of the test product first costs superpolynomial
error using stationarity and the cap, then replacing its underlying
path law costs \(C N^4(1+t)\varepsilon_N\). Thus the actual R157 heat
quadratic may use \(\mu_*\) and its own conditional kernels and mass mark
at any fixed polynomial time, including the existing physically priced
first-band scale. Pointwise equality of the old and new conditionals
is not claimed. In particular there is **no** transfer here of a sharp
spectral projector, the mass derivative of the filter, or a marked
operator derivative; one must redo any such argument with explicit
inputs. The native *unmarked* retained formulation permits \(\mu_*\)
in the subsequent search for a source-sensitive stationary joining.


For the old half-time convention this statement is applied to the
corresponding full covariance time. On \(\mu_*\) itself, directly split
the actual unmarked loss at \(d=a^{4/3}\). The part above \(d\) in the
heat pairing is at most \(C N^4 e^{-td}\), which is superpolynomial
for \(t\asymp a^{-41/30}\beta^{-2}\) since \(td\asymp a^{-1/30}\beta^{-2}\).
Thus a slow-source estimate proved **afresh under \(\mu_*\)** would
suffice for the old unmarked target without comparing slow projectors.
