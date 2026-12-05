# Heavy native Wilson: no radial cap on a genuinely coupled released temporal chain

## Scope and claim

Take the same genuine two literal fundamental-clover marks \(A,B\) on one
spatial bond at clocks \(0,t=T-1\), \(T=N/3\), mass \(m=-1/2\),
\(\beta=4\log N\), along even \(N\) divisible by \(3\).
Release in addition **every link on that same bond in a consecutive
interval \(I=[a,b]\)** in the central third of \([0,t]\).
Thus these \(K=b-a+1\) spectators share actual temporal Wilson
plaquettes. Their full fundamental SU(2) Haar measures are used;
no radius restriction, angular independence, or external source
proxy is imposed. Outside these \(K+2\) links every adjoint link is
the identity. Sum all fundamental center lifts of all links, not just
the no-defect sector.

There is an absolute \(\kappa>0\) such that for every such interval with
\(K+2\le\kappa\log N\) the actual compact, full-Pfaffian normalized
conditional yields \(P<0\), \(\widehat\delta>0\), and
\(P/\widehat\delta\to-3/2\) cofinally, uniformly in the permitted interval.
This is not the unrestricted exterior integral and does not close B08.3.3
or supply score credit. In particular it does not use an ambient
probability for any flat chart.

## 1. Genuine all-support AP Wilson Pfaffian gap for an arbitrary
## same-bond time profile

Use the original Wilson parameter 1 and AP time seam. If the fixed
spatial bond points along direction 1, set \(P_\pm=(1\pm\gamma_1)/2\).
For each clock the local perturbation is a sum of the two opposite
projected hoppings. Introduce its channel space
\((P_-\mathbb C^4)\oplus(P_+\mathbb C^4)\) tensored with adjoint color.
The injection \(U\) places the first summand at the left endpoint
and the second at the right; extraction \(V\) reads the first at
the right and the second at the left. Then on any set of varied clocks
the update is \(-U{\cal R}V\), with
\({\cal R}=\operatorname{diag}(\operatorname{Ad}q-1,
\operatorname{Ad}q^{-1}-1)\) at each varied clock, and
\(\|{\cal R}\|\le2\). Unvaried clocks set \({\cal R}=0\).

Let \(G_0=D_0^{-1}\) be the complete flat free AP Wilson inverse, and
\(H=-V G_0 U\) on the channels at all \(N\) clocks. Its AP temporal
Fourier block is a spatial Fourier average of
\(-V(p)D_0(p)^{-1}U(p)\), where \(U(p),V(p)\) are phase-weighted
unitaries: the two phase factors multiply mutually orthogonal spin
projectors which sum to identity. This property requires one spatial
bond, but puts no restriction on the number or arrangement of its
varied clocks. With \(h_\nu=1-\cos p_\nu\),
\[
 \sigma(D_0(p))^2={1\over4}+\sum_\nu h_\nu+
                       2\sum_{\mu<\nu}h_\mu h_\nu .
\]
This uses the actual AP \(p_0\), not a periodic operator.
Dropping nonnegative temporal terms only for the upper bound,
\[
 \|H\|\le N^{-3}\sum_{\mathbf p}
 [\,1/4+\sum_{i=1}^3 h_i+2\sum_{i<j}h_i h_j\,]^{-1/2}.
\]

The RHS is the tensor product trapezoidal average on \([0,\pi]^3\) with
\(n=N/2\) subintervals in each direction. The integrand is decreasing in
each variable. For one coordinate its trapezoidal average exceeds its
integral average by at most \((f(0)-f(\pi))/(2n)\le 1/n\):
the two endpoint Riemann sums bracket the integral, and their average is
the trapezoidal rule. Replacing the coordinate averages successively
costs at most \(3/n\) by positivity of the other average operators.
The integral average is \({<}.435\) by the exact upper Riemann
certificate below. Thus for even \(N\ge144\),
\[
 \|H\|<.477,\qquad \|H{\cal R}\|<.954 .
\]
Compression to any subset of clocks preserves this bound.
The matrix determinant lemma proves \(D\) invertible on the **entire
compact profile space** and with the original AP signs. In particular
the original oriented Majorana Pfaffian ratio is positive: connect
each actual \(q\) to identity and stay within the same uniform bound.
There is no selection of a new square-root phase. Every finite AP
matrix and its border retain their antenna and polarization maps.

Write \(V_S\) for the detached, exact spectator vacuum ratio
\(\operatorname{Pf}(CD_S)/\operatorname{Pf}(CD_0)\).
The size of the support need not be bounded:
\[
  |\log V_S|\le60\sum_{j\in I}r_j^2,\qquad r_j=|\operatorname{Im}q_j|.
\]
Indeed, with \(B=H_S{\cal R}_S\), real oriented
\(\log V_S=(1/2)\operatorname{Tr}\log(I+B)\). The linear
trace is bounded by \(16\|H\|\sum r_j^2\): free color is scalar and
\(|\operatorname{Tr}_{\rm ad}(\operatorname{Ad}q-1)|=4r_j^2\);
the two projected endpoint blocks have total spin multiplicity four.
Also \(\|{\cal R}_S\|_{\rm HS}^2=32\sum r_j^2\), since the two
nontrivial adjoint eigenphases yield sum \(8r_j^2\), with four spin copies.
The remaining trace log is bounded by
\(\|B\|_{\rm HS}^2/[2(1-\|B\|)]\) using the absolutely convergent
power series. Substitution gives a constant smaller than 60.
The same estimate holds when the two marks are included.
This positivity and centered quadratic log bound in particular hold
even on configurations later declared rare, including arbitrary
noncommuting spectator axes, with no lower-tail/zero division assumed.

### Exact certified spatial average

Divide \([0,\pi]\) into 32 intervals, bound each coordinate by the
left endpoint, and lower bound
\(h_k=1-\cos(\pi k/32)\) by an integer multiple of \(1/1024\).
The companion replay obtains a rational lower bound on \(\pi\)
from Machin's alternating series, uses the degree-20 alternating
**upper** cosine truncation on \([0,\pi]\), and floors the
resulting nonnegative lower bounds on \(h_k\).
For each of the \(32^3\) triples it rounds the inverse square root
up to denominator \(10^5\), by checking an integer square inequality.
The sum of these integer numerators is 1,422,899,525, giving
average \(1422899525/3276800000<.435\).
All 32,805 exact arithmetic checks passed. The alternation remainder
after degree 20 is negative because the remaining cosine term ratios
are less than one for \(x\le\pi<22/7\); the lower approximation to
\(\pi\) is safe because \(1-\cos x\) increases there.
This is a certified analytical quadrature bound for all stated cutoffs,
not an observed sample of finite \(N\).

## 2. Uniform signed Ward estimates after eliminating the genuinely
## arbitrary spectator profile

At fixed spectators, eliminate the actual sea first. For any two
original marked/source stencil neighborhoods \(X,Y\),
\[
 G_S(X,Y)=G_0(X,Y)+G_0(X,U_S){\cal R}_S
       (1+H_S{\cal R}_S)^{-1}G_0(V_S^{\rm ext},Y),
\]
with the sign absorbed by the update convention above
(\(V_S^{\rm ext}\) is extraction, not the scalar detached Pfaffian).
The middle factor has a **uniform** norm bound by part 1. The true
original free AP same-bond bound at macroscopic distance \(d\) is
\(C2^{-d}N^{-3/2}\), including both images; a magnetic external long
stub has the additional \(N^{-1}\) from its transverse momentum
multiplier. These are the original estimates from the reviewed
same-bond heavy Wilson calculation; no inverse with a modified
boundary or discarded AP arc is involved.

Put \(d_A=a\), \(d_B=t-b\), \(w=b-a\), and
\(\ell=2^{-t}N^{-3/2}\), \(\epsilon=2^wN^{-3/2}\).
The actual operator from one endpoint to the whole interval uses
the sum of the squares of its endpoint block estimates, hence
only a bounded geometric factor over the distinct clocks.
Thus AB decorations are \(O(\ell\epsilon)\), and self corrections
are \(O(2^{-2d_A}N^{-3})\), \(O(2^{-2d_B}N^{-3})\);
their product is \(O(\ell^2\epsilon^2)\).
All constants are independent of \(K\) and the spectator shapes,
without a small-radius hypothesis. A magnetic external decoration
keeps \(N^{-1}\) because it already occurs on its first long **free**
stub before the entire spectator inverse.

In \(V_S\) units the exact remaining bordered Pfaffian polynomial
has only the original two finite-rank marks and fixed literal source
slots. All constants in expanding it are fixed. Split every covariance
into its color-scalar flat part and decorations. Contract only the
flat local covariances within each mark first. Each genuine
independent mark angular integration is color invariant and contains
one adjoint odd source. If \(n\) is the number of AB lines and
\(h_A,h_B\) are its decorated self counts, the two remaining cut
degrees \(n+2h_A,n+2h_B\) are odd and at least three; a rank-one
invariant adjoint tensor vanishes. This proof does not assert
independent angles at the spectators. It remains valid at **every**
fixed spectator/current center label, because the two marks share no
plaquette with each other or the interval, so their original gauge
densities at fixed other links/centers are functions of their scalar
parts alone. In the identity face sector the two actual mark
densities are the aligned \(\exp(6\beta q_0)\) laws on canonical
positive scalar representatives.

Consequently the \(n=1\) tier needs both decorated self returns and
costs \(O(\ell^3\epsilon^2(1+\epsilon))\); \(n\ge3\) perturbed tiers
cost \(O(\ell^3(\epsilon+\epsilon^2+e^{-cN}))\), and unperturbed
higher tiers cost \(O(\ell^5)\). All surviving mark integrals have
one action rotation update at each mark as well as the literal
source, hence \(\beta^{-2}\) radial gain in the aligned sector.
With the original \(N^{-4}\) geometric factor the nonperturbed
aligned raw scale is \(S_* \asymp\beta^{-2}N^{-4}\ell^3\), in
\(V_S\) units. The original one-mark own-axis identity also removes
every short magnetic first stub, so every \(M\)-row and its error
gain \(N^{-1}\). A source can pair with the spectators only if the
intrinsic time support reaches original allowed lags, which is
excluded by this middle logarithmic interval; central faces with
no variable links have zero literal clover. In the identity center
sector the pure-electric vector has entries
\((e_0,e_1,-e_0,-e_1,0,0)\).
Therefore the exact folded quadratics have no pure-electric piece
and every error costs an actual \(N^{-1}\) somewhere:
\[
 {\rm error\ in\ either\ wedge}
 =O(S_*^2 T^{-1}(\epsilon+\epsilon^2+e^{-cN})).
\]
The original leading cold derivatives are
\(-(16/3)(81/512)^2\), \(+(32/9)(81/512)^2\)
in matched direct wedge units, already verified for the literal
source with both AP arcs. Use only this reviewed direct asymptotic,
not the earlier radial-source proxy. At arbitrary center defects
the same cut bound controls the raw row by \(C\beta^2 S_*\) in
\(V_S\) units **without** assuming the magnetic gain or no EE
midpoint, as is needed below. These comparisons are uniform
throughout the genuinely coupled Haar profile law.

## 3. Exact full-center rare weight, with matching local Haar volumes

Write each variable fundamental link in a canonical scalar-\(\ge0\)
hemisphere. Integrating all fundamental representatives is
equivalent to summing all mod-two link lifts and using normalized
Haar on canonical representatives; common factors cancel.
A canonical affected plaquette has scalar half trace \(c_p\).
For chain links four plaquettes each have trace \(q_{j0}\);
the temporal plaquettes use \(q_j\cdot q_{j+1}\) at adjacent
clocks, including the true flat neighbors at the boundaries.
At the isolated marks all six give their own scalar part.
Every other canonical face gives 1. Sum exactly over those
fundamental face signs arising as a mod-two coboundary, with
constant multiplicity of each image (the kernel size).
The identity face contribution is \(W_0=\exp[-\beta S_0]\),
\(S_0=\sum_p(1-c_p)\), after removal of the common \(\exp(\beta\#p)\).
For any canonical variables,
\[
 W_{\rm total}\le C\,2^{6M}\exp(-\beta S_{\rm abs}),\quad
 S_{\rm abs}=\sum_p(1-|c_p|),\quad M=K+2 .
\]
To see it, maximize each face sign separately, then upper bound
the shifted exact cochain set by **all** face patterns.
There are at most \(6M\) affected faces of uncertain sign, and
the remaining factor is at most \((1+N^{-8})^{6N^4}\le C\).
This is valid even if an interacting active plaquette has negative
canonical trace. We use it to bound the full, original weighted
event, not to replace its density by separate absolute plaquettes.

Set \(a_j=|q_j-1|=\sqrt{2(1-q_{j0})}\). The projective chord
\(d_{\rm pr}([q],[q'])=\min(|q-q'|,|q+q'|)\) is the quotient
metric on the unit quaternion sphere. Triangle inequality with
\([1]\) gives \(d_{\rm pr}([q_j],[q_{j+1}])\ge|a_j-a_{j+1}|\).
Hence the chain contributes at least
\(2\sum a_j^2+\frac12\sum(a_j-a_{j+1})^2\) to \(S_{\rm abs}\),
with neighboring \(a=0\) outside. Each isolated mark has mass
\(3a_j^2\). For a selected spectator \(j\), complete the square in
each neighboring variable \(b\):
\(2b^2+\frac12(a_j-b)^2\ge(2/5)a_j^2\).
A frozen neighbor gives the even stronger half. Thus
\(S_{\rm abs}\ge(14/5)a_j^2\) for each variable and
\(S_{\rm abs}\ge2\sum a_j^2\). If any \(q_{j0}<15/16\),
then \(a_j^2>1/8\), and 90/10 interpolation gives
\[
 S_{\rm abs}\ge {63\over200}+{1\over5}\sum a_j^2.
\]
The coefficient \(63/200\) is strictly above the \(1/4\)
threshold that would fail after conversion to \(N\).

Measure the center error in **actual detached vacuum units**.
The denominator \(\int V_S W_0\,dq\) has the same local Haar
power \(\beta^{-3M/2}\) as the upper bound:
restrict each true Haar variable to the cap \(a_j\le\beta^{-1/2}\).
On this actual set \(S_0\le4\sum a_j^2\le4M/\beta\),
by the triangle bound on the temporal differences and the
four spatial faces. Each cap has mass \(\ge c\beta^{-3/2}\).
Use part 1 for \(V_S\), never reciprocal sampling weight.
Conversely, on the bad radial event each exact Haar factor
\(\int \exp[-\beta a^2/5]dq \le C\beta^{-3/2}\);
this follows directly from the unit quaternion \(\sin^2\theta\,d\theta\)
measure on the hemisphere. Together with the full cochain bound
and \(V_S\le e^{60M}\), the desired ratio is
\[
 { \int_{\rm radial\ bad} V_S W_{\rm total}\,dq\over
     \int V_S W_0\,dq}
 \ \le e^{C M} N^{-63/50}.
\]
No uncomputed \(\beta^{-3M/2}\) reference normalization or
volume-growing Pf ratio is dropped.

On the complementary canonical sector \(q_{j0}\ge15/16\),
every active face has \(c_p\ge2(15/16)^2-1>3/4\).
Every nonzero exact center face pattern has at least six
negative faces: its dual square surface is closed; one
square requires a distinct neighboring square on each of
its four edges; and the total number is even since each
original link contributes to six faces. This remains true
on the stated cofinal tori, without excluding winding signs
from the state space. Therefore at fixed canonical variables
the center excess over its identity face term is at most
\[
 \sum_{k\ge6}\binom{6N^4}{k}N^{-6k}=O(N^{-12}).
\]
The center factors are positive and the spectator Pf is
center-blind. Choose a fixed \(\kappa>0\) so small that
\(C\kappa<0.04\) and \(\kappa\log 2<1\).
Then the combined bad law in \(V_S\)-weighted units is
\(p_{\rm bad}=O(N^{-1.22}+N^{-12})\).
This is a scoped estimate of weight in the actual released,
interacting chain and full fundamental-center conditional.
It presumes no probability of the fixed exterior itself.

## 4. Genuine weighted sign conclusion

Under the no-defect base law the two original marks have
independent \(6\beta\) radial laws and the spectators need
no independent orbit treatment for the bound in part 2:
each fixed spectator profile satisfies the same two-mark
comparison. Thus average its signed rows with the real
positive factor \(V_S\); this simply gives the same direct
asymptotic times \(\int V_S W_0\) since the pointwise relative
error is uniform. The full center correction, before
formation of the independent-history quadratics, is
\(O(p_{\rm bad}\beta^2 S_*)\) in the same units. Hence its
wedge error relative to \(S_*^2/T\) is
\(O(T\beta^2p_{\rm bad})=o(1)\), even allowing adverse
pure-electric midpoint rows. A common true positive
full-Pfaffian vacuum partition (part 1) divides all source
means, so leaves both signs and the ratio unchanged.
With \(w\le\kappa\log N\), \(\epsilon=o(1)\), proving the
claim for the original signed sources, coupled Haar law,
both AP arcs, and every fundamental center lift.


## Independent strengthening: no finite low-cutoff exception

An independent audit gave a sharper discrete bound. With the other
two spatial momenta fixed, the summand is \((A-B\cos p)^{-1/2}\)
with \(A>B>0\). Factor its denominator as
\(C(1-re^{ip})(1-re^{-ip})\), \(0<r<1\). Since
\(b_j=\binom{2j}{j}/4^j\) is positive decreasing, the Fourier
coefficients
\[
 a_k=C^{-1/2}\sum_{j\ge0}b_{j+k}b_j r^{2j+k}
\]
are decreasing for \(k\ge0\). The exact \(N\)-point average is
\(a_0+2\sum_{l\ge1}a_{lN}\), decreasing with \(N\).
Thus successively replacing the three spatial mesh lengths by
6 can only increase the average above, and its 64 weighted
triples have exact \(h=\{0,1/2,3/2,2\}\), multiplicities
\(1,2,2,1\). The same outward integer square test shows this
average is \(<.420\), so the full update norm is \(<.840\)
on all even \(3\)-divisible \(N\ge6\), not merely \(N\ge144\).
The remainder of the chain theorem remains cofinal; retaining
the deliberately conservative det/log-Pf and asymptotic constants
does not affect it.
