# R167: exact singleton radius pairing and the terminal held-score obstruction

D06 Issue #300, PR #303, Renko6626. Native Dot /root/singleton_source167.
Original Wilson–Majorana only. Input 757581676bcc9c82f6413dee0b21aa0df3a0dc09,
frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the true smooth positive
representative of R163, the common chart of R162, true singleton replacement
of R166, and the energy dual argument of R165. No signed conditional laws.

## Exact local pairing

Fix strong Wilson held data and all other active links, not a product
approximation. Write U=b exp(θn), with b the held staple mode, and
κ=β|B|. Let s=κ(1−cosθ). Push forward Haar:
sin²θ dθ = κ^-2 sqrt(s(2κ−s)) ds. Thus the exact normalized marginal of
s is the Gamma(3/2,1) law times w(s)/E_Gamma[w], where the unnormalized weight is
`w(s)=1_{0<s<2κ} sqrt(1−s/(2κ)) ∫ exp(F_*(b exp(θn))−F_*(b)) dn`.
Here dn is normalized uniform on S², and the other active links, fixed
in the full current conditional, remain in the full F_*.

Put H=C(1+logβ)^2. The R163 uniformly bounded one-link force and true
one-link Hessian bound yield
`F_*(b exp(θn))−F_*(b)=θ g·n+O(Hθ²)`, `|F_*(b exp(θn))−F_*(b)|≤Cθ`.
Taylor for the exponential on the actual bounded range and cancellation
of the first linear tilt against uniform dn show that the angular
integral differs from one by at most (CHθ²). Since θ²≤C s/κ
on the full sphere, `|w(s)−1|≤CH s/κ`. This also holds outside its
support with w=0, and normalization changes the weight by at most
O(H/κ) against each fixed Gamma polynomial moment. In particular
`∫(1+s²)|dν_W−dν_Γ|≤CH/κ`, uniformly in the full frozen exterior.
This is a radial estimate, not a total-variation statement for the
entire active mask or common tree logs.

Use the common part of the two radial densities and independent draws
from the two normalized residual densities; this defines exact marginals
and matches both radii on an event of probability ≥1−CH/κ. Given the
radii, use the exact true tilted angular law on the sphere and the exact
uniform angular Gaussian direction (any measurable pairing suffices).
If Z denotes the whitened Gaussian innovation and G=|Z|²/2, then
`E|s−G|²≤CH/κ`: on the mismatched part use (s−G)²≤2s²+2G²
and the weighted total variation. For each fixed Y, the Maxwell
conditional mean and covariance normalization are the genuine ones.
This one-link construction is compatible with the common clocks and
final unseen-Gaussian refresh in the private R167 proposal, because each
substep uses exact marginal kernels even conditioned on the full pair.
It pays no stand-alone power of a, and does not transport a gauge
orientation or a global retained Wilson source.

## Terminal mask identity: conditional shape distortion is energy-paid

Let \((X,Y)\) have any joining with stationary true and Gaussian marginals
at the start of one macro step. Fix a common mask chosen independently
of this pair. The true macro kernel is the R166 \(K\), with exact fallback
on weak held exteriors, and the Gaussian macro kernel is the exact
block projection \(Q\). Let \(P\) be the exact Wilson block projection
(onto the genuine held exterior). Then \(K\) is stationary, fixes all
\(P\)-measurable functions, and preserves that exterior pointwise.
With \(q_W,q_G\) arbitrary centered \(L^2\) source modes on their own
marginals, legal co-adapted poststates satisfy
\[
 \mathbb E[\overline{u(X')}\,q_G(Y')]
  =\mathbb E[\overline{Pu(X)}\,Qq_G(Y)]
     +\mathbb E[\overline{(u(X')-Pu(X))}\,q_G(Y')].
\]
The first term is entirely fixed by the incoming joining. Indeed
\(Pu(X')=Pu(X)\), and the Gaussian marginal conditional on the full
incoming pair is \(Q\). The second term has absolute value at most
\(\sqrt{\langle u,(I-P)u\rangle}\,\|q_G\|_2\): stationary Wilson
marginal plus held equality give
\(\mathbb E|u(X')-Pu(X)|^2=\|u-Pu\|_2^2\). Similarly, by Wilson
marginal stationarity and orthogonal projection,
\[
 \mathbb E[\overline{u(X')}\,q_W(X')]
  =\mathbb E[\overline{Pu(X)}\,Pq_W(X)]
                       +\langle u,(I-P)q_W\rangle .
\]
The last pairing has absolute value at most
\(\sqrt{\langle u,(I-P)u\rangle}\,\|q_W\|_2\). Thus the slow-source
mismatch differs from the incoming **held predictor** mismatch by
at most \((\|q_W\|_2+\|q_G\|_2)\sqrt{E_P(u)}\). Average over charts and
masks with Jensen and R162 form domination. For the physical source
modes with the existing polynomial-in-\(\beta\) norm cap, and a unit
test in the true slow band \(\delta=a^{4/3}\), the error is
\(O(\operatorname{poly}\beta\,a^{2/3})\). The corresponding physical
cross term costs \(O(\operatorname{poly}\beta\,a^{4/15})\) after
multiplication by \(a^{-2}K^8\). The energy proof does not use the
radial approximation and does not pay an unrestricted log-scale
residual.

If two legal macro couplings share the same incoming joining, changing
all their local radial or directional couplings on the FINAL macro
changes the terminal source overlap by at most twice the corresponding
energy-dual bound. This rules out treating optimal final heat-bath
noise matching as a supplier for the missing retained predictor,
unless that incoming predictor is separately aligned. It does not
impose a positive lower bound on the true D06 slow source and does
not rule out pathwise or initial-state alignment of the held predictions.
