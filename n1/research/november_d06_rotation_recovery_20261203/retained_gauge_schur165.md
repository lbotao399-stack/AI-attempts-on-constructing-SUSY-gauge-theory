# R165: the retained pure-gauge Hessian is a classical Wilson Schur form plus a bounded correction

D06 Issue #300, PR #303, original Wilson–Majorana, Renko6626, native root
with the strong-fiber input of
[retained_fermion_hessian165.md](retained_fermion_hessian165.md).
Exact parent a7fdc36992c1fecc66373aba8f17b01ee90f36a5, frozen
496b64b7c802cf87e13431a8b22630ea45a352a2. Same strong no-shared-plaquette
mask, actual Wilson action, real mass profile and normalized smooth
positive representative; no signed conditionals.

Write the literal pure-gauge action on the fiber as
\[
  V_W(y,z)=V_{\rm held}(y)-\sum_{e\in S}\kappa_e(y)\langle b_e(y),z_e\rangle ,
 \quad \kappa_e=\beta|B_e(y)| .
\]
Its unique active minimum on the strong region is \(z=b(y)\). The
classical partially minimized action \(C(y)=V_{\rm held}(y)-\sum_e\kappa_e(y)\)
differs from the pure-gauge *integrated* action only by
\[
 V_{W,\rm eff}-C=\sum_e h(\kappa_e),
 \qquad h(\kappa)=\kappa-\log Z_{\rm vMF}(\kappa).
\]
Using normalized spherical vMF at scale \(\kappa\), set \(c\) to its
radial first coordinate. Its moment and Poincaré estimates yield
\(h'=1-\mathbb E c=O(\beta^{-1})\) and
\(h''=-{\rm Var}(c)=O(\beta^{-2})\); for the latter apply its gap
\(c'\beta\) to \(c\) and use \(|\nabla c|^2\le2(1-c)\).
For an arbitrary simultaneous real product-geodesic retained direction
\(a\), the same genuine bounded-overlap staple calculus gives
\(\|\kappa'\|_2\le C\beta\|a\|_2\) and
\(\|\kappa''\|_1\le C\beta\|a\|_2^2\). Therefore
\[
 |\operatorname{Hess}(V_{W,\rm eff}-C)(a,a)|\le C\|a\|_2^2 .
\]
This is an operator estimate unweighted by the number of gauge
variables, not closeness of the gauge densities in total variation.

At a fixed strong \(y\) evaluate the true Hessian blocks of \(V_W\)
at \((y,b(y))\) in the product metric. The active Hessian is exactly
\(H_{zz}=\bigoplus_{e\in S}\kappa_e I\) on tangent spaces. Differentiate
the active critical equation \(\nabla_z V_W(y,b(y))=0\); the result is
\(H_{zz}D b(y)[a]=-H_{zy}a\). The derivative of \(C\) in \(y\) is
the held derivative of \(V_W\) at its active minimum, because the
active first derivative vanishes. Differentiating it once more gives
the exact compact Schur identity
\[
 \operatorname{Hess} C=H_{yy}-H_{yz}H_{zz}^{-1}H_{zy}.
\]
The use of covariant Hessians in product geometry is important:
\(b(y)\) is not a linearizer of the compact action. No condition of
stationarity in the held variables is required. Adding the independently
bounded actual fermion-source correction, the full retained \(\mu_*\)
action in the held-link block has this classical compact Schur Hessian
plus \(O((1+\log\beta)^2)\) in operator norm. Pure gauge has no mass
derivatives. The leading Schur term is a short-range retained geometric
operator since \(H_{zz}\) is block diagonal.

At the special flat identity retained exterior the form is the Maxwell
partial minimum: for each edited star, one shared tangent is optimized
over its six plaquettes; its minimizer is the mean of their oriented
three-held-link tangents. At that flat point \(\kappa'=0\), and the
integrated rather than minimized pure-gauge Hessian reweights each
star's nonnegative residual by \(\mathbb E_{\rm vMF(6\beta)}c=
1+O(\beta^{-1})\), leaving the held-only plaquettes unchanged. This
last flat calculation does not bound the physical probability or the
Schur spectrum on nonflat exteriors. Neither the Schur identity nor
the bounded correction implies retained convexity, a second-step gap,
or an angular mass-source result. Those require actual control of
the retained geometry and its law.

