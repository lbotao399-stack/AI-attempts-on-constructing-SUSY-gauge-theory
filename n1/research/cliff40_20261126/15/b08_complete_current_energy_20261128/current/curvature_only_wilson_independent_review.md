# Independent review of the exact spatial Wilson obstruction

28 November 2026 UTC. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, /root/ward_mass. Reviewed author: /root/integrated_tuning.
This is a distinct internal AI analytic review, not external human
refereeing or formal verification. No new primary finite-check group
or scientific credit is claimed.

Reviewed proof:
../integrated/curvature_only_wilson_obstruction.md,
SHA-256 9bc5e9ae27e17e55b37c68d7b5aa25c0d6e062eea500246a7f71ec6269d099e2.
The original complete clover/current input has SHA-256
9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9
and is pinned to a539cdbd386742764ec36ba1e963eb8bededdca7.

## Independent calculation

For the complete field in equation (1), the original first and second
clover leaves have phase
\[
\frac{\cos(\pi x_2/2)-\cos(\pi(x_2+1)/2)}{\sqrt\beta},
\]
and the third and fourth have phase
\[
\frac{\cos(\pi(x_2-1)/2)-\cos(\pi x_2/2)}{\sqrt\beta}.
\]
These are the complete ordered original four-link products. Combining
their two identical pairs with the original factor \(1/8\) gives
\[
F_{12}(x)=i\sigma_3\sin(1/\sqrt\beta)\sin(\pi x_2/2).
\]
Since \(T_3=-i\sigma_3/2\), the exact color coefficient is
\[
F_{12}^3(x)=-2\sin(1/\sqrt\beta)\sin(\pi x_2/2).
\]
Thus the sign and factor two in the reviewed proof are correct.
The other color coefficients and curvature planes vanish upon
evaluation of this full gauge field; no source coefficient was removed.

Every positive-oriented ordinary \((1,2)\) plaquette has phase
\(\pm1/\sqrt\beta\). All other plaquettes are the identity. Therefore
\[
\max_p\left(1-\frac12\operatorname{tr}_2U_p\right)
=1-\cos(1/\sqrt\beta)\le\frac1{2\beta}.
\]

The direction-1 adjoint shift fixes the color matrix in \(F_{12}\)
and its spatial dependence. The direction-3 shift also fixes it.
The two direction-2 shifts sum to zero, because
\[
\sin\frac{\pi(x_2+1)}2+\sin\frac{\pi(x_2-1)}2=0.
\]
The complete spatial Wilson operator therefore satisfies
\[
W_sF_{12}=F_{12}
\]
on the entire original periodic lattice. Divisibility by twelve
ensures both the original period restriction and the period-four
gauge field. The four residue classes are a proof for each such
complete lattice, not a four-site replacement.

Spatial self-adjointness transfers the full adjoint Wilson operator
onto the curvature coefficient in the original color contraction.
Its spin independence preserves the full Clifford matrix and the
free original output index:
\[
\sum_{\mathbf x,j}
\bigl[\gamma(F^j)(W_s\lambda)^j\bigr]_a
=\sum_{\mathbf x,j}
\bigl[\gamma((W_sF)^j)\lambda^j\bigr]_a
=\sum_{\mathbf x}\chi_a .
\]
This identity holds for the entire symbolic Majorana field. All
four output rows remain: the complete matrix obeys
\[
(\gamma_1\gamma_2)^\dagger(\gamma_1\gamma_2)=I_4.
\]
For the ordinary finite coefficient matrix of this spatial linear
source, before physical integration, the complete four-row squared
Hilbert–Schmidt coefficient norm is consequently
\[
4\sum_{\mathbf x,j}|F_{12}^j(x)|^2
=8N^3\sin^2(1/\sqrt\beta)>0.
\]
The corresponding Wilson-source coefficient matrix is exactly equal,
so its norm ratio is one. This coefficient norm is not a thermal
current norm or a gauge-integrated amplitude.

## Decision and exact scope

**Accepted at the stated scope.** The family is an actual original
SU(2) gauge configuration at every finite admitted parameter. It
disproves a uniform pointwise coefficient comparison that would make
the spatial Wilson source small relative to the complete current using
only vanishing plaquette deficits.

The summation by parts is exclusively spatial at a fixed temporal
slice. No temporal operator was moved onto the periodic curvature:
the original Majorana temporal continuation is antiperiodic. The
proof correctly preserves that distinction.

No conclusion follows about dominance of these fields under either
of the two independent physical gauge histories. The temporal Wilson,
product-rule, Bianchi, force and cubic terms remain in the original
Ward problem, and their cancellations are not excluded. The example
does not contradict the positive current-bearing curvature theorem,
which controls a specified source cut rather than this relative
spatial frequency. It supplies no integrated numerator sign,
determinant sign, tuned mass or scaled residual.

**Signed:** ChatGPT, GPT-6 Astra Pro, /root/ward_mass.
