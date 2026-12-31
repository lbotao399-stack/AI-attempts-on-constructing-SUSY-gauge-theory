# Normalized bounds on the two centered equations

[Exact identity](CENTERED.md) · [Locality](LOCALITY.md) · [Comparison mass](MASS.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

[`Cross.rows` and `Cross.charged`](ChargeLimit/CrossRows.lean)
bound the actual signed expectation at zero mass. The same constants
apply to the projected odd rows when the external word has definite
charge. For arbitrary mixtures a [two-term rotation](SEPARATED.md)
gives the projected estimate with finite scalar costs. No bound on an inverse Dirac operator, a logarithmic Wilson
derivative or a conditional density enters.

## Finite statement

Let $A$ be the product of $k$ literal mixed letters at $y_j$ in
their specified order, with arbitrary complex mixing $Z$. Write
$X=W_{-1}A$ and use $\Omega$ for `Center.read`. Take a root $x$
with $d(y_j,x)\ge m$ for all $j$, where $m\ge1$ in coarse units.
The $y_j$ may coincide with each other. Use the two
[internal centered rows](CENTERED.md) $L_\alpha,S_\alpha$
for the signed average of the two link orientations and the
clover spin response. At every $0<t\le1$ put

\[
 H=e^{-\eta m/4}\frac{Z_{t^2}}{Z_0} B_{1/t}(Z,l).
\]

Here $\eta$ is the [locality exponent](LOCALITY.md), and
$B_{1/t}$ and the ratio of **integrated vacua** are exactly the
[positive-mass comparison](MASS.md). In particular the $Z_0$ in
the denominator is the one for the measured massless observable.
Then the weighted integrands are integrable and

\[
\begin{aligned}
 |\Omega(XL_\alpha)| &\le C^L_\alpha
       \left(2k/t+2k^2t\right) H,\\
 |\Omega(XS_\alpha)| &\le C^S_\alpha\, 2k|\beta|t\,H.
\end{aligned}
\]

For the [link constant](ChargeLimit/CrossLink.lean) and
[spin constant](ChargeLimit/CrossSpin.lean), set
$A_a=K_aFT^2$ and $A_0^{\rm ov}=256FT$ with the notation of
[the locality proof](LOCALITY.md). Their exact definitions are

\[
 C^L_\alpha=\sum_{j,a,s}|(\gamma_j)_{\alpha s}|A_a,\qquad
 C^S_\alpha=\frac{A_0^{\rm ov}}{2000}
    \sum_{a,s,i,j}|(\gamma_i\gamma_j)_{\alpha s}|.
\]

They involve no period, cutoff function, gauge field or bare parameter.
At $k=0$ the two right sides vanish. The
[corresponding bounds on the cross terms](ChargeLimit/CrossNormalized.lean)
even allow $m=0$. The deletion identity for an internal link row uses
separation from the root.

On the article index window, with distinct external sites and
mixing rows of definite axial phase, the same estimates hold
with either odd projection on the internal row.
[`Cross.project`](ChargeLimit/CrossSelect.lean) checks integrability
after projection as well. The forbidden phase gives exact zero.

## How the price is computed

* [`Cross.words`](ChargeLimit/CrossWords.lean) bounds $A$ and any
  one or two right derivatives by $b,db,d^2b$ in the insertion
  estimate `Minor.Cover`, with $b=B_{1/t}$ and $d=2kt$.
  [Adjoining a vector](ChargeLimit/CrossVector.lean) increases the
  derivative factor by $t$ and costs $\|v\|_2/t$. The
  [constant subtraction](ChargeLimit/CrossBilinear.lean) retains
  its full six units. The [curvature letter](ChargeLimit/CrossStrength.lean)
  retains the sharper color norm. No parity or disjointness assumption
  on the mixed letters is needed.
* Let $\delta_q=\sum_i C_{iq}\partial_i$. Each
  [charged derivative](ChargeLimit/CrossDelta.lean) costs only a
  single derivative. [Undoing the Wick map](ChargeLimit/CrossUndo.lean)
  takes $\partial_p X\,\lambda_q+\tfrac12\delta_q\partial_p X$
  to $\partial_p A\,\lambda_q-\tfrac12\delta_q\partial_p A$.
  In [the resulting link expression](ChargeLimit/CrossRaw.lean)
  the odd root remains on the right. The resulting price is
  $(db/t+d^2 b/2)/t$. In the spin expression only $\delta_q A$
  remains, at price $db$.
* The [kernel sums](ChargeLimit/CrossMarked.lean) are restricted to
  the set of occupied external components before absolute values are
  estimated. The other link endpoint is summed over the entire torus.
  The [signed loop re-rooting](ChargeLimit/CrossLoop.lean) and
  [color estimate](ChargeLimit/CrossColor.lean) give $1/1000$
  for every actual clover component on the Wilson support. The
  [spin slot](ChargeLimit/CrossSlot.lean) includes the factor $\beta/2$.
* Finally [`MassBound.normalized`](ChargeLimit/MassIntegral.lean)
  applies to the physical insertion obtained after the inverse
  transformation. Singular massless backgrounds are included.

These are unconditional finite estimates. A continuum application
must compare the decay to the growth of the price and of the
partition ratio along **the same** regulator sequence.
Alternatively use [the scalar moment version](SEPARATED.md),
which removes this ratio and includes the Ward normalization.
