# A nonzero four-gluino term of the first Wilsonian action

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and B08.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the tree evaluation (2)](overlap_hard_correlations_flat_dec24.md)
through **2ee130360962058534ee60baa47d233c57c4ba15**
and [the logarithmic axial identity (2)–(4)](overlap_hard_correlations_axial_dec24.md).
Keep the original massless adjoint theory and the
actual retained logarithm. Use $F_4$ there, with
$\chi=\sqrt{2/3}\,\psi$ as in the prior chiral sum rule.
Write $[F_4]_L$ for an ordered coefficient.
There are an integer $l$ and numbers $c,C>0$ independent
of $\beta,N$ such that at every prescribed retained cell
$x$, for all sufficiently large $\beta$,
$$
 \boxed{\displaystyle
    c\ \le\ \beta
      \sum_{\substack{L\ {\rm ordered\ four\text{-}subsets}\\
           \mathrm{all\ cells\ within\ }l\mathrm{\ of\ }x}}
                E\,|[F_4]_L|\ \le\ C .}                              \tag{1}
$$
Use each subset in the original order once. The sum may
be restricted to terms with at least two slots at $x$.
For the original $\chi$ logarithm the coefficients in (1)
are multiplied by $(3/2)^2$. The estimate concerns the
uncontracted retained four-field interaction at range
bounded in **lattice** units. It gives no noncoincident
physical interaction witness.

## 1. A single orbit of differentiated hard links

At identity links mark the hard edge in direction 1
starting at $r=(1,1,0,0)$ in every cell, using directions
$1,2,3,4$ in tree order. The first digit is less than
two and one later digit is nonzero, so this edge is
neither solved nor in the tree. Move all these links
at unit sphere speed in the same Lie direction. Let
$R$ denote the differential of the adjoint forward
transport in that direction. Then $R^*=-R$ and
$\|R\|=2$: for example the generator $\mathrm i\sigma_3$
has unit fundamental norm and rotates the other two
Pauli directions at speed two. A reversed convention
for the transport changes the direction of $R$.
Use the full [November shifts and Wilson kernel, lines 20–51](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L51).

The homogeneous variation commutes with cell translations
including the thermal lift. In a Bloch sector of coarse
momentum $p$ there are 81 fine positions. At the continuous
symbol value $p=0$, $Q^T$ includes the constant fine mode
with coefficient $1/9$ on each site. Use $H=\gamma H_0$
and the exact November stencil with
$\operatorname{diff}_\mu=(T_\mu-T_\mu^*)/2$,
$\operatorname{lap}_\mu=1-(T_\mu+T_\mu^*)/2$ for the
signed shifts $T_\mu$. On constants at the free point
$H=-\gamma$, $D=0$, $G_0 Q^T=Q^T$, $QG_0=Q$. A dot
denotes this common hard-link derivative. Since one
such hop occurs per cell,
$$
 \begin{aligned}
 Q\dot T_1 Q^T&=R/81,\qquad
 Q\dot T_1^* Q^T=-R/81,\qquad
 Q\dot H Q^T=\gamma\gamma_1 R/81,\\
 Q\,\partial_t\operatorname{sign}H\,Q^T&=\gamma\gamma_1 R/81,\\
 \dot A_{\rm f}(0)&=2QG_0\dot D G_0Q^T=\gamma_1 R/81 .
 \end{aligned}                                                       \tag{2}
$$
For the second line the constant subspace reduces the
unperturbed $H$. The resolvent derivative between these
two constant legs thus uses only $\pm1$ eigenvalues of
$-\gamma$. The insertion anticommutes with that matrix.
The sign divided difference across its opposite eigenvalues
is $(1-(-1))/(1-(-1))=1$. This explains also the factor
two in the last line cancelling the one-half of $D$.

The actual torus has no $p=0$ thermal momentum. Take
zero spatial momentum and time momentum $3\pi/N$.
The 81-site symbols are continuous in these phases:
the Wilson stencil is a finite Laurent polynomial,
the gapped sign uses fixed contours, and the accretivity
of the lift at zero follows also by continuity from
these allowed momenta. The same holds for the first
derivative by the inverse identities. Thus
$\|\dot A_{\rm f}(p)\|\ge1/81$ at the indicated allowed
momentum for all sufficiently large $N$.

## 2. Local positivity

Write $i(z)$ for the selected mark at cell $z$ in
a hard frame with this as one of its unit directions.
At fixed input cell $x$ the Fourier symbol in (2)
is a sum over output displacements of the homogeneous
derivative blocks with unit-modulus phases. This follows
by applying the kernel to a Bloch wave and using signed
translation to interchange the choice of starting or
ending cell. Consequently
$$
 \frac1{81}\le
    \sum_{\substack{y,z\\\mathrm{cells}}}
                 \|(\partial_{i(z)} A_{\rm f})_{yx}\|_{\rm HS}.
$$
Here and below $\partial_i A_{\rm f}$ means differentiate
first at a single hard coordinate, then evaluate at
identity. By [kernels (1)](overlap_hard_correlations_kernels_dec24.md)
the tail outside a fixed ball of radius $l_0$ about
$x$ on either cell costs at most $1/162$ on choosing
$l_0$ sufficiently large. Cauchy–Schwarz on the two
remaining lists and $K^0_{\rm f}\le24$ give
$$
 \begin{aligned}
 \operatorname{Tr}\big[
     (\partial_i A_{\rm f})^\dagger (K^0_{\rm f})^{ij}_{\rm inv}
                      (\partial_j A_{\rm f})\big]_{xx}
 &\ge \frac{1}{24\cdot162^2(2l_0+1)^8}=:c_0>0 .
 \end{aligned}
$$
The lower bound applies to each of the twelve input
slots taken **together**, by the trace. No positivity
of an individual complex four-slot coefficient was
used. By axial (4) and tree evaluation (2), traced
in the frame at $x$, this gives
$$
                     \beta E\operatorname{Tr}V_{xx}\ge c_0/2       \tag{3}
$$
eventually. The trace is frame invariant.

## 3. Removing the index term and the distant tail

For a skew matrix $M$ the coefficient on two ordered
slots of $\psi^T M\psi$ equals twice the corresponding
entry. In axial (3), $C'\gamma V$ is skew as the
conditional average of $C'(A-E_c A)\gamma(A-E_c A)$.
Also $C'\operatorname{Cov}_c(\nu,A)$ is skew.
Since $C'\gamma$ is unitary and $V_{xx}\ge0$,
$\|(C'\gamma V)_{xx}\|_{\rm HS}\ge
\operatorname{Tr}V_{xx}/\sqrt{12}$. By (3) and the
exponentially small index covariance of axial (1),
the sum of the absolute expected sizes, meaning
$E|\cdot|$ on each ordered two-slot coefficient at
$x$, of $\beta\mathcal T F_4$ is bounded below by
a fixed positive number. In this contraction the two
differentiated slots must lie at one common cell
since $\gamma C'^{-1}$ acts onsite. All matrix entries
of this contraction have modulus at most one.

From [action (4)](overlap_hard_correlations_action_dec24.md)
the part with that cell farther than $l$ costs
at most $C\sum_{j>l\ {\rm distance\ shells}}(1+j)^3e^{-c j}$
after multiplication by $\beta$. Choose $l$ fixed to
retain half the lower bound. Triangle inequality
and the at most twelve ordered choices of differentiated
slots within any four-slot word give (1). The upper
bound follows from the same action estimate. This proof
uses neither a one-link conditioning nor the covariance
of a fermion bilinear after the final Berezin integral.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
