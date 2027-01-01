# The finite Wilson reference measure

[Haar density](HAARCOS.md) · [Weighted covariance](NEUMANN.md) · [Concentration](TILT.md) · [Verification](VERIFY.md)

Use the free links of the actual tree slice at the identity. There are
\(45N^4\) links and \(135N^4\) real angles. For the zero extension \(E\)
to the reserved edges, let
\[
 V_\beta(u)=\beta S_W(\Phi(Eu))
   -\sum_{e\ {\rm free}}\log\cos(u_{e,1})
\]
with zero-based indexing. Here \(S_W=\sum_p(1-\operatorname{tr}U_p/2)\).
Integrate \(e^{-V_\beta}\) on the sup cube of radius \(r\), with
\(0<r\le\min(1,L.\mathrm{radius})\) for the previously constructed
chart bounds \(L\). The cube can be taken half-open or closed.
[`barrier_factor`](ChargeLimit/WallJacobian.lean) checks the exact
Haar factor on this cube. The reference law has no plaquette cutoff.
Comparison to a cutoff marginal requires a separate argument.

## Estimates

Write \(B=L.B\), and take a positive fine coordinate function \(W\)
with \(|W_i/W_j-1|\le(4608B)^{-1}\) whenever the site distance is at
most one. Put \(m_i=W_{\iota(i)}^2\) on free components.

* [`BoxLaw.lower`](ChargeLimit/WallLower.lean) proves the weighted
  Hessian condition for \(\kappa=\beta/1024\) at every \(\beta>0\).
  [`Region.mixed`](ChargeLimit/WallLaw.lean) applies it to covariance.
* [`BoxLaw.centered`](ChargeLimit/WallCenter.lean) proves exact zero
  means by a color conjugation that flips each specified coordinate.
* [`Region.square`, `Region.tail` and `Region.excursion`](ChargeLimit/WallLaw.lean)
  give, for \(\beta\ge1\), any coordinate and any \(a>0\),
  \[
    \mathbb E u_i^2\le1024/\beta,\qquad
    \mathbb P(\|u\|_\infty\ge a)\le270N^4e^{-\beta a^2/2048}.
  \]
  The last bound also controls the absolute expectation of a signed
  integrand vanishing inside the smaller cube, times its supremum.

## Constants

In each plaquette remove the weight at one vertex and its reciprocal
in the two Hessian slots. [The local error](ChargeLimit/WallPerturb.lean)
is at most \(3B\delta\|Y_p\|^2\), \(\delta=(4608B)^{-1}\).
Incidence gives \(18B\delta\sum_iY_i^2\) for the total.
The unweighted gap \(1/128\) for \(4S_W\) therefore leaves
[a weighted gap of at least \(1/256\)](ChargeLimit/WallGap.lean).
Conversion to \(S_W\) contributes the factor \(1/4\). Differentiation
of the negative Haar log gives [a diagonal secant squared](ChargeLimit/WallSecant.lean),
which is nonnegative under every such weight.
