# An entire series of unmodified physical overlap rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18, D01, D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the prescribed action and tests](overlap_thermal_rows_target_dec23.md)
and [projection (1)–(2)](overlap_thermal_rows_projection_dec23.md)
at **b4659ed1b3136781b064f8bc9cbc34ebe5765c7c**. In this note
$$
                         a\beta^{-1/10}\le m\le1 .                    \tag{1}
$$
The physical volume may be fixed or growing as prescribed.
In particular take $m=a\beta^{-1/10}$. The engineering mass
$m/a$ then tends to zero. This is a statement on a regulated
trajectory with positive mass at each cutoff.

## 1. Conditional integral and exterior norm

Allow any number of separately labeled equation and ordinary
smears, including on top of one another, with both chiralities.
Every $v_i(x)=a^2 R_{i,x}^T f_i(ax)$ uses the test class of
[transverse §1](overlap_thermal_rows_transverse_dec23.md)
with support in a common fixed physical box. In particular each
label can use its own width, origin and permitted path.
The terms in the ordered source exponential couple to
$$
         a^{-1/2}v_i^T D_m\lambda,\qquad
         a^{1/2}v_i^T\lambda ,
$$
respectively, before the original equation subtraction. In the
first expression stack $a^{-1/2}v_i^T$ into $F$, use odd
equation sources $\xi$ on the left and multiply by
$\exp(-\xi^T F D_m C^{-1}F^T\xi/2)$.
There is no operation on a pair of ordinary fields.

Take equation sources first. Denote by $H$ the resulting
conditional source polynomial divided by the vacuum
Pfaffian, with all gauge links retained. Denote by
$H_{\rm mix}$ the exponential of its mixed quadratic part
alone. Both use the **source** signs. On the gauge support
$m>0$ makes $D_m$ invertible. By [square completion and the
equation contact](physical_gluino_equation_contacts.md),
blob **300320df98048a49fc8316a4abe5372381745765**, using
$D_m^TC=CD_m$, the three upper blocks of the skew exponent
matrix of $H$ are
$$
      0,\qquad v_i^T C^{-1}v_j,\qquad
                      a v_i^T D_m^{-1} C^{-1}v_j .                   \tag{2}
$$
Thus $H=H_{\rm mix}$ times the exponential of the last quadratic.
An exponent with matrix $B$ means $\frac12\eta^T B\eta$
on its ordered odd variables $\eta$, so each ordered pair
appears exactly once. An ordered coefficient of degree $n$
is converted to field order by the factor $(-1)^{n(n-1)/2}$.
All mixed entries cost at most a support constant by the
counting norm. Formula (2) keeps the original, possibly very
small, eigenvalues also on sectors with $p_0=0$.

For a finite list and nonnegative radii $r_i$ let
$\|\cdot\|_r$ sum the moduli of the coefficients of ordered
subsets, with one $r_i$ per occurring odd variable.
This is the exterior weighted sum used for source estimates.
It is submultiplicative by the disjoint-subset product formula.
With $\sum_{i\ {\rm tags}} r_i\le R$ and $R<\infty$ fixed, we have
$$
 \boxed{\displaystyle
    \mathbb E_m\sup\|H-H_{\rm mix}\|_r
                   \le C_R d^4\beta^{-1/50}.}                       \tag{3}
$$
The supremum includes all allowed columns, radii and finite
list lengths, without a factor depending on the number of tags.
At fixed cutoff one may take countably dense values of the
finite row arrays and radii for each length, and then the union.
This gives the same measurable supremum by continuity.
In particular (3) holds before taking the absolute value off
any full-link integral. Multiplication by any bounded gauge
spectator of modulus at most one is allowed.

Indeed the exponential of the mixed quadratic has norm at most
$e^{C R^2}$. On the common event the last quadratic has norm
at most $C R^2 d^4\beta^{-1/50}$ by projection (2). Subtract its
constant exponential term and use $e^x-1\le xe^x$ for $x\ge0$.
On the complement use $\|D_m^{-1}\|\le1/m$ and the support
bound on every $v_i$. Its whole contribution is at most
$$
             2\exp[-V s+C R^2(1+\beta^{1/10})]
$$
with $s=\ell^{33}\beta^{-3/2}$. Since $V$ grows exponentially
in $\beta$, this proves (3). By passage through increasing finite
lists it also gives the absolutely summed countable series at
summable radii. No change of action or ratio of vacuum integrals
has been used.

## 2. Four ordinary sources and the kernel

For four ordinary rows put $B_{ij}=a v_i^T D_m^{-1}C^{-1}v_j$.
The actual ordered field and source coefficients agree at
degree four. On the same event their modulus is bounded by
$$
   |B_{12}B_{34}-B_{13}B_{24}+B_{14}B_{23}|
                 \le C d^8\beta^{-1/25}.
$$
The bound persists in absolute first moment with a larger
constant by the same exception estimate.
With $\Pi_0$ the **entire** kernel projection of $D$, the
exact-kernel part of $B_{ij}$ is
$(a/m)v_i^T\Pi_0 C^{-1}v_j$. At a field with precisely four
kernel slots the positive-mass Pfaffian has a factor $m^2$,
since each such singular value is $m$ and the determinant
has exponent $1/2$. Thus the product of two kernel terms
has precisely the power that can survive in the undivided
zero-mass polynomial. On (1) its contribution, including its
three pairings, obeys the same bound in units of $Z_m$ by
projection §3. All the other poles are included in (3)
without separately discarding configurations with small
singular values. This calculation does not divide by $p_0$
or replace $Z_m$ by $Z_0$.

## 3. Joint tests and the surviving limit in one frame

If all labels use the same transport at each site, their mixed
entry equals
$$
                  a^4\sum_{x\ {\rm sites}} f_i(ax)^T C^{-1} f_j(ax).
$$
For globally smooth, fixed physical tests it differs from
$\int f_i(X)^T C^{-1} f_j(X)\,d^4X$ by at most $C a$
on the indicated unit balls by quadrature. This statement
is uniform in the common path and allowed width. Use the
fixed torus integral with spin signs there, the compact
support integral in four-space on the growing sequence.
The source exponential made with the continuum entries
differs from $H_{\rm mix}$ by at most $C_R a$ in norm.
Combining (3) with [gauge paths (2)](overlap_thermal_rows_gauge_dec23.md)
therefore gives convergence of the full series, as a measure
on any fixed list of physical edges, in the sum of coefficient
variation masses. Its error is bounded by
$$
           C_R\left(d^4\beta^{-1/50}+a+
                          q^{3/2}\beta^{-1/16}\ell^{20}\right),     \tag{4}
$$
where $q$ counts distinct subdivided intervals. Indeed use
the actual conditional error in (3) against the same physical
gauge law, then use the variation bound on the scalar vacuum
only. This even allows growing lists for which the last term
vanishes. The vacuum component is one in the empty observation.

At $k$ equation and $l$ ordinary positions, allow a smooth
joint test $\Phi$ supported in a fixed box. Put $n=k+l$.
The contact is zero unless $k=l$. In field order it is the
kernel of
$$
       (-1)^{k(k-1)/2}
       \det\left[-\int f_i(X)^T C^{-1}f_{k+j}(X)\,d^4X
                            \right]_{1\le i,j\le k},                \tag{5}
$$
times the Haar reading. That is, use the determinant's signs,
identify the two arguments of each pair and integrate a
four-volume for each pair. This retains the contact at every
overlap of pair diagonals. For a nonzero example choose two
spin columns with $f^T C^{-1}g\ne0$, one common color and
multiply by the same real nonzero compactly supported bump.
At $k=l=1$ the result is minus this pairing times the integral
of the squared bump.

For the error in (5) multiply the bracket of (4) by
$C_n\|\Phi\|_{C^{6n+2}}$. Indeed embed the support in a larger
periodic box, with fixed one-row cutoffs equal to one there,
and expand in Fourier series. For largest frequency modulus
$M$ there are at most $C_n(1+M)^{4n-1}$ frequency vectors
in the shell, the coefficient is bounded by
$C_n(1+M)^{-6n-2}\|\Phi\|_{C^{6n+2}}$, and rescaling the
factors to the unit Lipschitz ball costs at most
$C_n(1+M)^n$. The product is summable. On the fixed torus
use the appropriate periodic or half-shifted momenta in each
argument, or finitely many local lifts. This proves distributional
convergence, including equal-site terms. The test is a smooth
joint test of independent arguments. Point restriction of that
distribution to obtain a new unbounded composite requires its
own estimate.

The limit of separated ordinary propagation on these rows is
zero. In particular the entire estimate is not an interaction
witness. It gives neither the unrestricted original blocking
norm nor the massless vacuum comparison nor a proof at
the interacting critical trajectory.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
