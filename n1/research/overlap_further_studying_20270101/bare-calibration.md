# A common bare normalization of the chiral square

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Fix one selected original AP trajectory
and its four-space limit. Keep the hypotheses of
[Witness (3),(14)–(22)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md),
[Common (1)–(4)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
and [Tangent (1)–(2)](../overlap_adjoint_20261205/overlap_schedule_tangent_dec26.md)
on these real fitted histories. We also use their input estimates.
In particular the last pin is blob
ffd0ec4dda00d0dd630947703869f086a53e975a. We identify its response
with the field coefficient in [Mass ratio](mass-ratio.md) and
remove the dependence on a varying reference level. This uses
the mass response already in the repository. There is no
calculation of a perturbative supercharge here.

## 1. The insertion

Let $a$ be the common microscopic spacing and $\mathsf b$
the actual Wilson coefficient there, including the specified
collar shift. Let $m_\pm(o)$ be the unweighted centered
site stencil of Witness (1) in its signed convention.
Use precisely the same orientation on both schedules. Set
\[
 B_{\pm,N}(f)=\frac{a}{\mathsf b}\sum_o f(ao)m_\pm(o),
 \qquad S_{\pm,N}^{\rm uv}(f)=\sqrt3\,B_{\pm,N}(f).                \tag{1}
\]
All assertions on products for now concern separated supports.
Use the full original AP denominator. For a raw rather than
centered letter the internal two-slot contact must be included
as in [Signed charge §1](signed-charge.md). In particular (1)
has no extensive vacuum background. The superscript specifies
the normalization by the opposite-chirality short distance test
below. It is a choice of units and does not specify an
instanton measure convention.

Use $M_s^i,\lambda_s^i,h_s^i,G_i,Z_i$ of Mass ratio (1).
For the increasing schedule the factor denoted by $\lambda$
in Tangent, suppressing the scheme label, is
\[
       d_s=(h_{s+1}/h_s)^2\lambda_s .
\]
In the original
scheme $d_s=\lambda_s$.

To check that the matrices agree, restrict
[Columns (4)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
to the even weight three and a constant test. There is no lower
reading, and no derivative on that profile. At the bare end
the columns are the same alternating spin pairs with unit
reading. At each step their average at the parent is
$L^{-4}\sum_u T_sD^u_{s+1}(1)$. Reading this fixes the
matrix, and right multiplication by its inverse gives
$D_s(1)$. This is exactly
[Inverse (1)](../overlap_adjoint_20261205/overlap_division_inverse_dec24.md)
used in Tangent, by downward induction with the common
placement and linear support choices. This check concerns
the actual columns including exceptional increments. Applying
$T_s$ to $h_{s+1}^2 D_{s+1}$ and reading the output relative
to $h_s^2 D_s$ gives the stated factor. In particular the
weight correction does not act a second time on $G$.

Write, on either scheme without its label,
\[
 K_{i,t}=\frac{\beta_i}{\beta_t}\prod_{i\le s<t}d_s,\qquad
 \mathcal C_i=\frac{a_i^3\beta_i}{h_i^2 K_{i,N}}\frac{\mathsf b}{\beta_N}.
\]
Here $i$ is now a **level**. The field of reference $i$ uses
the corresponding tail of $G$. For $i=0$ its pure insertion
at cutoff is exactly
\[
       a Z\sum_o f(ao)m_\pm(o)=\mathcal C_0 B_{\pm,N}(f).          \tag{2}
\]
Indeed $h_N^2\prod\lambda_s=h_0^2\prod d_s$ and
$\beta_N=\mathsf b+2\kappa$ by
[Trajectory (3)](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md)
and Common (1). The factor $\mathsf b/\beta_N$ distinguishes
the coefficient in the Wilson exponential from the input to the
first blocking step after the quadratic collar term is included.
It is common to both schemes. The same identity holds from any eligible
level $i$. Equation (2) is a polynomial identity on the
common mesh with the same external fit. It holds in each
index sector separately and on an auxiliary law to which we
give those coefficients.

## 2. Absolute calibration of (1)

For the old prescription let $\mathcal C_{\rm old}$ denote
the ordered limit of its $\mathcal C_0$, finite and strictly
positive by Witness (3),(17). Taking the limits of (2) is
legitimate for separated words by the convergence of $G$,
the finite-dimensional field estimates and positivity of
this scalar limit. Thus $B_\pm=\mathsf M_\pm/\mathcal C_{\rm old}$
on these tests. Witness (19),(22) gives exactly
\[
 \lim_{r\downarrow0} r^{-2}\log^2(1/r)\,
       \omega(S_+^{\rm uv}S_-^{\rm uv};F_r)=I(F),\qquad
 I(F)=\int\frac{F(y,z)}{|y-z|^6}\,dy\,dz.                          \tag{3}
\]
The equal-sign readings in this test tend to zero after the
same rescaling. In fact the coefficient $\mathfrak b$ in
Witness is $\mathcal C_{\rm old}^2/3$. This also explains
the factor $\sqrt3$.

Under the separated chiral Ward hypotheses let
$\xi_{\rm uv}=\omega(S_+^{\rm uv}(f) S_+^{\rm uv}(g))$ for
disjoint unit-integral bumps. This is independent of the
bumps. By the finite axial selection, at eventual disjoint
supports its defining sequence uses just $\nu=4$ in the
numerator and $\nu=0$ in the denominator, or $\nu=-4$
for the reflected pair. In the plus convention it is
\[
 \xi_{\rm uv}=\lim_d\lim_N
 \frac{3a^2}{\mathsf b^2}
 \frac{\displaystyle\int_{\nu=4}\sum_{o,p}
       f(ao)g(ap)m_+(o)m_+(p)\,d\mu}
      {\displaystyle\int_{\nu=0}1\,d\mu}
        =\frac{3\,\xi_{\rm old}}{\mathcal C_{\rm old}^{\,2}} .     \tag{4}
\]
The integrals include all Berezin saturations. This formula
fixes the observable without any fitted mass matrix at the
measurement stage. A proof of the value or nonvanishing of
(4) requires more than (3).

## 3. Moving the reference on the same bare data

Now take the increasing schedule with terminal reference $x$
of Common (1). Keep its initial data fixed as $x$ increases
through that construction. Put $n_0$ equal to the side in
sites of the **selecting AP box** at the new reference, and
$S_x=\exp((\log\log x)^2)$. Tangent (2) gives
\[
 \left|\log\frac{\mathcal C_0 h_0^2}{a_0^3 x}\right|
   \le C\left((1+\log x)^{-30}
     +\frac{(1+\log x)^{1/100}}{n_0}
     +\frac{(1+\log x)^2}{S_x}\right)=:\delta_x .                   \tag{5}
\]
Here we used $|\beta_0/x-1|\le(1+\log x)^{-30}/40$
and absorbed $|\log(\mathsf b/\beta_N)|=O_\kappa(1/x_N)$
in the first term after the delay. This last correction
vanishes at fixed reference as the cutoff is removed.
No estimate of a reflected form at a scale moving with $x$
is needed. Since $n_0\ge b_0^2$ and $b_0=\lceil(\log x)^2\rceil$,
$\delta_x=o(1)$ uniformly on the admitted tail. The
reference may move through different common subsequences
of one original selection. Convergence of the increasing
$\mathcal C_0$ on each joint choice follows by the uniform
Cauchy estimate of Tangent applied above each fixed level
and convergence of fixed prefixes. Alternatively take an
accumulation point in (5) at fixed $x$.

Write $A=a_0^1$ for the original reference spacing. Then
$(a_0/A)^3=\exp[-\pi^2(x-x_*)]$ **exactly** by Common (1).
In the ordered limits, writing $h=h_0$ in the new scheme,
\[
 \begin{split}
 \frac{Z_2}{Z_1}
   &=\frac{A^3x}{h^2\mathcal C_{\rm old}}\,
                 e^{-\pi^2(x-x_*)+\theta_x},\\
 \xi_2&=\frac{A^6x^2}{3h^4}\,
                 e^{-2\pi^2(x-x_*)+2\theta_x}\xi_{\rm uv},
                      \qquad |\theta_x|\le\delta_x .               \tag{6}
 \end{split}
\]
The ratio means the limit of the finite ratios. These
identities follow by using (2) on both sides of the
comparison. In particular $\theta_x$ need not have
the same value on different selections. The exponent
uses the slope $3/\pi^2$ relating the two references,
not the schedule used for estimates at subsequent levels.

With the additional transmission and patch inputs of
[Action rate (2)](action-rate.md) at even **one** fixed $x$,
(6) implies
\[
 \xi_{\rm uv}\ge
   \frac{3 h^4}{A^6 x^2}
      \exp[-2\pi^2 x_*-\epsilon x-2\delta_x]>0 .                   \tag{7}
\]
A strict bound at one admissible reference suffices. Sending
$x$ to infinity in this lower bound alone gives zero.
If $\xi_{\rm uv}\ne0$, (6) fixes both the exponential and
the power of $x$ of $\xi_2$ for all subsequent common
selections of this same physical limit. In the secondary
basis of [Weight four (2)](weight-four.md) made with
$S^{\rm uv}$ the first coefficient is then $-\xi_{\rm uv}$,
subject to its homotopy and class assumptions. Neither the
comparison at the small period nor that homotopy follows
from the normalization.

[Rational checks](test_np_calibration.py) change the slot
weights at every joint and compare every tail on two
different factorizations of a common bare lattice.
