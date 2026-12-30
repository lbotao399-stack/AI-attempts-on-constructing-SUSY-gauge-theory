# Comparing conditional excess integrals on gauge histories

Use PI = protected_index_weight at 2e90ae4cc365489f5bd511cdacfdc84745e7ccce,
in particular odds.md (O1) and diffuse.md (F1). F denotes
n1/research/overlap_d11_nonexact_center_flux_20261226 at main
2132234d97c878a75827fbc268fe8642d228f42d. Keep one fixed closed
background, the original fundamental SU(2) Wilson and collar weight,
equal even sides, four AP seams, the massless adjoint half-overlap
and **one** Majorana with its original orientation. No new sea
mass is needed.

Let $T=I,A$ with $k_T=h,r$ as in (O1). Take $A$ unrestricted or
containing the whole tube of (F1), with no dependence on threshold.
Write $G=\mu_B/G_B$ for the pure gauge probability of F/pressure,
$V=N^4$, $s_*=(1+\log\beta)^{33}\beta^{-3/2}$ (the entropy rate
called $s$ in F/pressure), and $u=1/\beta$. Work at any
$0<t\le u$, covering $t=\lambda^{r/2}$ at fixed physical side.
For $0\le y\le u$ put
$$
 W_T(y)=\mathbf1_T\prod_{i>k_T}\max(\sigma_i,y),\qquad
 Q_T(y)=G[W_T(y)],\qquad dP_{T,y}=W_T(y)\,dG/Q_T(y).
$$
The $\sigma_i$ count one slot per skew pair, in increasing order.
For $y>0$ this is exactly the conditional clip law since the first
$k_T$ slots vanish. At zero use the undivided deletion products,
including possible additional zero modes. This $Q_T$ differs from
PI/odds by the common pure normalization.

## 1. A conditional diagnostic with vanishing additive error

Fix a gauge observation $H$ as in §2 with reference distribution
$\gamma$ under $G$. It records conditional quantiles of actual
local gauge data. One may keep continuous readings, quantize them
at any resolution or reveal an adaptive sequence within the same
observations. Conditional on $H=b$ use the **same pure gauge
disintegration** $G_b$ for both sectors at every height. Put
$$
 Q_T(y,b)=G_b[W_T(y)],\quad
 m_T(y,b)=G_b[(n(y)-k_T)W_T(y)]/Q_T(y,b),\quad
 D_b(t)=\int_0^t(m_I(y,b)-m_A(y,b))\,\frac{dy}{y}.
$$
Count only where the conditional denominators are positive.
Call a history matched if $Q_I(0,b)Q_A(0,b)>0$.
The $D(t)$ of (O1) uses the corresponding unconditional means.

For the observations below, take $J$ separated translated copies
in the torus and set $\eta=Vs_*/J$. Assume $\eta=o(1)$.
A fixed placement requires translation-invariant restrictions
and covariantly translated probes. Otherwise use one uniformly
random placement among the copies and include it in the history.
For every $0<\delta\le1$,
$$
 \gamma\{b\text{ unmatched or }|D_b(t)-D(t)|>\delta\}
                  \le C\eta/\delta^2 .                              \tag{H1}
$$
In particular a median of the matched readings under the pure
reference gives $D(t)$ to $O(\sqrt\eta)$, including its sign up to
this uncertainty. A cutoff-independent upper bound on $D_b(t)$
on any fixed positive reference fraction suffices to bound $D(t)$
from above. One can test this without knowing any sector normalizer.
The same applies to $L(t)$ with
$$
 L_b(t)=\log\frac{t^r Q_A(t,b)}{t^h Q_I(t,b)}
$$
and to $L(t)+D(t)$ using the corresponding sum. These are
pointwise-in-$t$ probability bounds, with uniform constants.

There is a more precise average using endpoint distributions.
Let $p_{Ty}(b)=Q_T(y,b)/Q_T(y)$, take
$v=\min(1,p_{I0},p_{It},p_{A0},p_{At})$ and put
$dw=v\,d\gamma/\gamma[v]$. Then $\gamma[v]\ge1-C\sqrt\eta$ and
$$
 \left|D(t)-\int D_b(t)\,dw\right|\le C\eta,\qquad
 \int |D_b(t)-D(t)|^2dw\le C\eta.                                   \tag{H2}
$$
There is no oscillation hypothesis on counts inside any fiber and
no multiplier depending on the length of the log interval. The
same weight works for $L$ and the sum. Neither estimate takes
absolute values before integrating the signed count difference.

## 2. Observations and the entropy gain

For example take a box of $l$ lattice sites per axis, and the
positive links with both endpoints there, $l\ge2$. Condition under
$G$ on its exterior links. The internal conditional law is exactly
product Haar times the corrected face factors meeting the internal
links, normalized on that box. For a chosen face containing an
internal link use the conditional cumulative distribution function
of its corrected fundamental trace, evaluated at the actual trace.
It is uniform on $[0,1]$ given the exterior. Indeed the conditional
density is absolutely continuous, and at fixed other links the
trace is the trace of a Haar translate or its inverse, without
atoms. Conditional kernels at exceptional exteriors can be chosen
arbitrarily. This probe is gauge invariant and uses the local
staples in the single-link case. More generally each probe
must depend only on its own internal mask and the common exterior
of **all** copies, and have a fixed conditional reference
distribution independent of that exterior. A condition on the
reference distribution alone would allow shared data from other
interiors. One can take several conditional ranks successively by
conditioning also on previous readings when the successive
conditional distributions are atomless.

Place $J=\lfloor N/(l+2)\rfloor^4$ translates with gaps, so no
plaquette meets two internal masks. Given the joint exterior,
the pure interiors factorize by the actual product of face
weights and their individual conditional distributions are
unchanged. Since the conditional observation law is constant,
the translated observations have product reference law even
after integrating out the exterior. The same construction works
for an array of $m$ links inside one box with no common plaquette
between distinct links. Observe their $m$ separate one-link
ranks given all other links. This gives an entire vector of
uniform coordinates. For $l^4 s_*=o(1)$ these examples give
$\eta\le C l^4s_*=o(1)$. Arbitrary postprocessing using only
such a vector is allowed. Neither raw exterior links nor the
index can silently be appended to the observations.

First we prove, uniformly in $T$ and $0\le y\le u$,
$$
              {\rm KL}(P_{T,y}\Vert G)\le C V s_* .                 \tag{H3}
$$
In F/pressure notation, (5) at zero mass and second power,
§1 item 1 and (3) give
$$
 G[C(u)^2]\le (Z_{0,0}/G_0)^2 e^{CVs_*}
              \le (z_h/G_B)^2 e^{CVs_*}.
$$
Indeed the pure normalization cost and $(1+\beta)N^3$ are within
$CVs_*$. Since $W_T(y)\le u^{-k_T} C(u)$, this bounds the second
moment. Also $Q_I(y)\ge z_h/G_B$ since $H_h$ vanishes outside
$I$. For $A$ use (F1) to get $Q_A(y)\ge Q_A(0)\ge
(z_h/G_B)e^{-o(M)}$ with $M=V\beta^{-3-1/100000}$ and
$\lambda\le1$. Jensen under the tilted law now gives (H3) via
the log second moment of its density. This invokes the smooth
anchor and pressure assumptions of (F1). More generally the proof
works with any verified lower bound of $e^{-CVs_*}$ in these units.
Positive endpoint mass alone gives no uniform (H3).

Relative entropy of the observed vector against the product
reference dominates the sum of its marginal relative entropies,
by the chain rule and convexity. It is at most (H3) by data
processing. If the restrictions are translation invariant and the
probes translate covariantly, the $J$ marginal costs are equal.
Use **all** lattice translations here, moving the translated
representative back by fundamental link signs and the AP cuts by
spin site signs as in F/sources.md 74–85. Corrected traces and
their conditional pure distributions transport by this same
change of variables. All the adjoint data transform on one
common spin-color space, without independent changes of variables
on overlapping charts. If translation symmetry is unavailable,
choose a uniform independent index of one of the $J$ copies and
include that index in $H$. The marginal entropy is then their
average by the chain rule. Thus either way
$$
          \int p_{Ty}\log p_{Ty}\,d\gamma\le C\eta .                 \tag{H4}
$$
In the latter case the probability claims include the recorded
random placement. Product structure has only been used under $G$.

There is also a version with **arbitrary separation**. Let
$\mathcal C$ consist of all links in one positive direction
whose starting coordinates have prescribed parities in the three
transverse directions. These $V/8$ links share no plaquette.
Observe $m$ of their one-link ranks at arbitrary locations, using
all translates preserving $\mathcal C$. The entire class of ranks
has product law under $G$. In any fixed order the relative entropy
of a tuple against its product reference is bounded by the sum,
over its members, of their expected conditional entropy costs
given **all** predecessors in the class. This follows by the chain
rule and convexity on forgetting the absent predecessors. Sum over
the translates with multiplicity. Each member is used exactly $m$
times by transitivity and the sum of full-predecessor costs is at
most (H3). Thus (H4) and the conclusions apply with $\eta=m s_*$
whenever $m s_*=o(1)$, using the same choice between symmetry
and a uniformly recorded placement. The tuples may overlap.

## 3. Signed transfer without a bound on exceptional histories

The link space and observations are standard Borel, so one
disintegration suffices. At matched histories $Q_T(y,b)$ is
nondecreasing and continuous down to zero by bounded convergence.
On each positive compact interval, the product rule in $\log y$
and Fubini give
$$
         \int_0^t m_T(y,b)\,\frac{dy}{y}
              =\log Q_T(t,b)-\log Q_T(0,b)<\infty .
$$
Indeed the products are uniformly Lipschitz in $\log y$ at
fixed cutoff with constant $6V$, and the derivative ignores the
finite set of ties at each field. Integrate the log derivative
before taking the lower endpoint. The same proof works under
$G$. Subtraction gives the exact identity
$$
 D_b-D=\log p_{It}-\log p_{I0}-\log p_{At}+\log p_{A0}.              \tag{H5}
$$
For $L_b-L$ use $\log p_{At}-\log p_{It}$. In particular only the
two zero-endpoint terms survive in the sum.

For any of these four densities $p$, (H4) bounds
$\int(\sqrt p-1)^2d\gamma$ by $C\eta$, using
$(\sqrt p-1)^2\le p\log p-p+1$. The union bound outside the
common event $|\sqrt p-1|\le\delta/32$ proves (H1) by (H5).
Cauchy gives $\gamma[1-v]\le C\sqrt\eta$.
Also for any of the four $p$,
$$
 \int_{\{p>0\}}\frac{(p-v)^2}{p}\,d\gamma
 \le4\int(\sqrt p-\sqrt v)^2d\gamma\le C\eta ,
$$
since $v\le p$ and $(1-\sqrt v)^2$ is bounded by the sum of
the four squared deviations. Thus
$\operatorname{KL}(w\Vert p\gamma)\le
\int_{p>0}(v/\gamma[v]-p)^2/p\,d\gamma\le C\eta$.
The inequality
$\min(1,p)(\log p)^2\le4(\sqrt p-1)^2$ for $p>0$
bounds every log term in $L^2(w)$. Integrating (H5), the
normalization $\int\log(dw/d\gamma)\,dw$ cancels, giving the
error with signs
$$
 \int D_b\,dw-D
   =K_{I0}-K_{It}-K_{A0}+K_{At},\qquad
 K_{Ty}=\operatorname{KL}(w\Vert p_{Ty}\gamma).
$$
This proves (H2). In particular each separate nonnegative score
integral has finite $w$-mean by its two-endpoint formula, so
averaging the signed count integrals in either order is valid.
No such integrability under the full pure history distribution
is needed. Arbitrarily large conditional errors on rare histories,
or unmatched histories, are consistent with the result.

For a concrete falsification test, for any specified $t$ as above
one can compare $m_I(y,b)$ and $m_A(y,b)$ on the **same** conditional
pure law. An upper bound independent of cutoff on the integral
of the positive part of their difference on, say, one quarter of
the pure histories bounds $D(t)$ by (H1). Conversely if the
signed integral exceeds a diverging lower bound on any fixed
positive fraction then $D(t)$ diverges. Analogous tests with the
conditional odds added apply directly in (O1). The entropy and
matching gains give neither of those outcomes by themselves. No
comparison across inequivalent fluxes or volume limit follows.
