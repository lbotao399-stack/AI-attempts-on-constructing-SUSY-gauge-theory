# A two-breaking singularity in the original Wilson integral

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E08
at E07, E15 and E16. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC.
Keep [the specified Wilson reading](wilson_repeated_target_dec23.md)
at $m=0$, with terminal test one. There are no breaking
counterterms in the following measurement.

## 1. Physical spin tests and result

Fix one orthonormal external color $i$ and one increasing
plane $p$. Write $\gamma^p$ for its bivector. Choose a unit
spinor $u$, put $v=\gamma^p u$, and use the antilinear spin
operation
$$
                  \mathcal Ju=\gamma_5 C^{-1}\overline u .
$$
The Euclidean grading $\gamma_5$ is the ordered product of the
four Hermitian gamma matrices. The bar conjugates the spinor
entries. For a real smooth compactly supported test $f$, take
a real smooth compactly supported $\chi$ equal to one near its
support. Write the following three tested fields using the
actual time-last transport $R_y$:
$$
\begin{aligned}
 E_u(f)&= a^{3/2}\sum_{y\ {\rm sites}}
                   f(ay)\,u^TC(R_y D_W(0)\lambda(y))^i,\\
 B_v(\chi)&=a^{-1/2}\sum_{x\ {\rm sites}}
                   \chi(ax)\,v^\dagger B(x)/g,\\
 F(f)&=a^2\sum_{z\ {\rm sites}}f(az)(R_zF_p(z))^i/g .
\end{aligned}                                                       \tag{1}
$$
The operator in the first line acts on the full gluino field
before site evaluation. The label $E_u$ denotes an equation,
distinct from the gauge force $E_\mu$. In a pair of equations
always use the original quadratic equation correction. There
is no summation on the fixed color or plane. For the original
ordered field expectation one has
$$
\boxed{\displaystyle
 \liminf_{j\to\infty}
 -a^2\operatorname{Re}
 \langle E_u(f) E_{\mathcal Ju}(f)
         B_v(\chi)B_{\mathcal Jv}(\chi)\rangle_0
       \ \ge\ \frac{1}{16 K_1(p,p)}
                     \int_{\mathbb R^4} f(X)^2\,d^4X .}              \tag{2}
$$
Here $K_1$ is [the vertical clover coefficient (1)](wilson_magnetic_cells_dec23.md),
strictly positive and below $2/3$. The factor $a^2$ diagnoses
the singularity with all physical weights in (1) unchanged.

## 2. Two ordered derivatives

Let $\mathbb E_0$ and $P_L$ be as in [the crossed estimate (4)](wilson_repeated_trace_dec23.md).
For fixed links use brackets $[\,\cdot\,]_P$ for the finite
pairing operation with field covariance $P_L$ and empty
coefficient one. Contracting the first equation against a
word amounts to the left odd derivative $d_u$ replacing
$\lambda(y)$ by $a^{3/2}f(ay)R_y^T e_i\,u$, where $e_i$ is the
chosen color basis vector. Indeed $u^T C C^{-1}=u^T$.
Act on the original ordered factors **before** performing
the remaining pairings. Set
$$
                  X(v,u)=a[d_u B_v(\chi)]_P .                      \tag{3}
$$
This scalar is linear in $u$ and conjugate linear in $v$.
With $w=\mathcal Ju$ the two equations give
$-d_w d_u$ on the two breakings: moving past the second
equation gives the first minus and the quadratic term removes
precisely the direct equation pairing. This is exact on the
undivided coefficients at all links by
[the mixed minor (3)](wilson_critical_products_dec21.md).
Use [the signed polynomial replacement (3)](wilson_current_products_polynomial_dec23.md)
only afterwards. Its error is negligible at every power here.

For $A=B_v(\chi)$ and $B'=B_{\mathcal Jv}(\chi)$ the expansion is
$$
 d_wd_u(AB')=
     (d_uA)(d_wB')-(d_wA)(d_uB')
       +(d_wd_uA)B'+A(d_wd_uB') .                                 \tag{4}
$$
All contributions of the first two products paired **within**
each factor, after multiplication by $a^2$, give
$$
 X(v,u)X(\mathcal Jv,\mathcal Ju)
             -X(v,\mathcal Ju)X(\mathcal Jv,u)
            =|X(v,u)|^2+|X(v,\mathcal Ju)|^2 .                    \tag{5}
$$

To check (5), let $J=\gamma_5 C^{-1}$ so $\mathcal Ju=J\bar u$.
The unitary skew charge satisfies
$\gamma_\mu^T C=-C\gamma_\mu$ and $\gamma_5^TC=C\gamma_5$.
Thus $\gamma_\mu J=J\bar\gamma_\mu$ and
$J^T C J=-C^{-1}=\bar C$. Since $\overline{C^{-1}}=-C$,
$J\bar J=-1$ and $J$ is unitary. The real adjoint shifts and
seam signs imply $D J=J\bar D$ and likewise for its adjoint,
where $D=D_W(0)$. As $C^{-1}=J\overline{C^{-1}}J^T$, the
geometric polynomial and its skew part satisfy
$P_L=J\overline{P_L}J^T$ on the full lattice. Every coefficient
in the [linear terms (4)](wilson_joint_current_pole_dec23.md)
intertwines $\mathcal J$ since the curvature and force are
real color vectors. In the cubic the scalar bilinear transforms
by $J^TCJ=\bar C$ and the marked $D$ intertwines for the same
real link variation. Therefore $X(\mathcal Jv,\mathcal Ju)
=\overline{X(v,u)}$. Applying this with $\mathcal Ju$ in the
second place gives $X(\mathcal Jv,u)=-\overline{X(v,\mathcal Ju)}$.
These two identities give (5). The two tests belong to the
same signed integral.

## 3. Terms that might cancel the determinant

The cubic part of $B/g$ carries a factor $g/4$. Its remaining
coefficients are bounded and have sites $x,x,x\pm\hat\mu$ by
[the two derivative blocks in §2](wilson_equation_current_tensor_dec23.md).
In a crossed pairing of the first two terms of (4), each
differentiated breaking has two surviving slots. Both must
be cubics and both pairs must cross. The four site weights,
including $a^2$, give $a^4$ at anchors $x,z$ before their
sums. The bounded transports give no growth. The two propagators
have precisely the allowed offsets in
[the crossed estimate (5)](wilson_repeated_trace_dec23.md).
The full absolute contribution is at most $C g^2(1+\log\beta)$.

In either last term of (4) the twice-hit factor is a cubic.
Its single remaining slot must be paired across. Hence the
second breaking anchor is within $2L+2$ steps, with at most a
power of $\beta$ choices. The second factor may be linear or
cubic with its other two slots paired internally. Retain all
placements and both possible orders.

* If both partners are at $x$, the assigned two colors agree.
  The alternating color tensor in the two derivative blocks
  kills the result exactly. If one partner is the neighbor and
  the hop is temporal inside the cell, then
  $R_x\operatorname{Ad}(U_{x\leftarrow y})R_y^T=1$ and the same
  argument applies. This uses both hop orientations.
* Put $A_0=\lceil\beta^5\rceil$. Positions within $5A_0$ of a cell face
  cost $C a^{-3}\beta^D$ choices for $x$ on the support, for
  some fixed $D$. With the $a^4$ above and all-field polynomial
  bounds, these terms cost at most $C a\beta^{D'}$.
* For a spatial neighbor outside this layer call the twice-hit
  anchor $x$ in either order of the two factors. The two
  assigned sites are $x$ and $y=x\pm\hat\mu$ on different
  spatial columns, at the same time $x_0$ within the same cell.
  Their only long transports are $R_x$ and $R_y$, or their
  transposes. Select the straight time bonds of the $x$ column
  from $x_0-3A_0$ to $x_0-2A_0$. The whole interval lies on
  $R_x$ above the base slice, none on $R_y$. The other anchor
  $z$ obeys $|z-x|_1\le2L+2$ by the compulsory crossing pair.
  The two cubic derivative blocks use only the single hop
  at their respective anchors. The linear clover, central
  difference, Dirac and plaquette-force terms use only bonds
  within four steps of $z$. Each expanded $P_L$, including
  a possible internal pair at $z$, starts within one step of
  $x$ or $z$ in either ordering and has length at most $2L$.
  Thus **all** those bonds lie in the ball of radius $4L+7$
  around $x$, disjoint from the selected interval for large
  $\beta$. This bound on the union needs no separation between
  the two local neighborhoods. The unhit breaking carries no
  path, and the terminal multiplier here is one.

  Split $R_x$ at the two cuts. Its outer portions and $R_y$
  are coordinate-monotone up to reversal. Treat each other
  expanded bond as a one-step carrier. The selected segment
  has doubled spin two and no other carrier uses any of its
  bonds. [Strips (1)](wilson_cell_strips_dec22.md) thus applies
  directly without requiring several paths to share a cut.
  Its physical periods are $36(3^{3j})^2=N$ here and its cube
  hypothesis $Z_2/Z_1\le2$ holds by the signed-law input.
  Neither estimate depends on the external dilation.
  The expansion and carrier dimensions cost $e^{C'L}$ by
  [polynomial §§1,4](wilson_current_products_polynomial_dec23.md).
  Hence the fixed-placement bound is $C\exp(C'L-c'\beta^4)$
  apart from polynomial factors. It applies in the full measure.
  Since $L=\lceil\beta^{7/2}\rceil$ this pays all position sums.

Thus the final two terms are negligible after gauge integration.
No positivity was used to discard an individual signed summand.
Equations (4)–(5) now prove
$$
 -a^2\langle E_u E_{\mathcal Ju} B_v B_{\mathcal Jv}\rangle_0
   =\mathbb E_0\big[|X(v,u)|^2+|X(v,\mathcal Ju)|^2\big]+o(1).
                                                                    \tag{6}
$$

## 4. A lower bound with the original curvature

The [one-breaking pole (2)](wilson_joint_current_pole_dec23.md),
blob **f32c0d40e02b1751ccba5ba71c6b1ae5148cf220**, gives
$$
 \mathbb E_0[X(v,u)F(f)]=\tfrac14\int f^2+o(1).
$$
Indeed $v^\dagger\gamma^p u=1$ and $\chi f=f$.
The signed replacement in (3) gives the same mixed integral
up to negligible error. The [two clovers (2)](wilson_magnetic_cells_dec23.md)
give $\mathbb E_0 F(f)^2=K_1(p,p)\int f^2+o(1)$. The integrals
are over physical four-space. For $f\ne0$ Cauchy–Schwarz in
the positive bare-zero gauge law applied to these two identities
and (6) proves (2). For $f=0$ both sides vanish. The estimate
is independent of any positivity claim at a negative bare mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
