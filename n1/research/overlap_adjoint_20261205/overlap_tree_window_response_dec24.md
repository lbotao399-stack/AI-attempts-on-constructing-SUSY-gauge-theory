# Resolvent response to a distributed line rotation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the original law and stencil](overlap_tree_window_target_dec24.md)
and [rotation (1)–(4)](overlap_tree_window_rotation_dec24.md)
at **df42e1d9f40d52535b12f440b178ad6f9d248462**.

## 1. Removing all auxiliary displacements

Write $A=\Gamma D$ in the operator estimates below. This is
Hermitian with $A^2=|D|^2$. Use
$$
 L=\lceil\beta^{1+1/16}\rceil,\qquad
 t=(L\beta^{1/256})^{-1},\qquad
 B_t=\frac{t^2}{A^2+t^2}
    =\frac{t}{2\mathrm i}\big[(A-\mathrm i t)^{-1}-(A+\mathrm i t)^{-1}\big].
$$
On link fields outside the original support extend $A$ by
$(\Gamma+f(H))/2$ with a fixed real smooth compactly supported
$f$ equal to the sign on $1/2\le |x|\le7$. The extension is
Hermitian and $0\le B_t\le1$ everywhere. On physical fields
it gives exactly the original operator.

Take any two columns $v,w$ of counting norm at most one with
one signed adjoint path per site acting on deterministic spin
and color coefficients. Norms are independent of the field.
Allow zero coefficients and arbitrary overlap of the paths.
In the designated interval each path uses at most $L$ axial
bonds counted with multiplicity. This holds for each ascending
corner-to-site path in the target, by monotonicity in that
axis and span less than the period. Both orientations in a
matrix product are allowed.

At any fixed field $U$ apply the same independent displacements
$z$ of variance $\sigma^2=\beta^{-1/16}$ as in rotation §3.
For the resulting field $U'$,
$$
 \begin{aligned}
 \mathbb E_z\|v(U')-v(U)\|^2&\le C\sigma^2,\\
 \mathbb E_z\|(B_t(U')-B_t(U))\psi\|&\le C\sigma/(Lt)
                                     \qquad(\|\psi\|\le1).
 \end{aligned}                                                       \tag{1}
$$
Here $\psi$ can depend on $U$ but is fixed before $z$. The
first estimate uses the path telescope in the original order.
Each moving link contributes at most $4|z_x|/L$ on its line.
The triangle inequality in Gaussian second mean applies also
to repeated variables. Square and sum with the squared site
coefficients.

For the second estimate, the original nearest-neighbor stencil
gives for every such fixed column $\phi$
$$
 \mathbb E_z\|(H(U')-H(U))\phi\|^2
                   \le C(\sigma/L)^2\|\phi\|^2 .
$$
Use the same single-link estimate and bounded incidence at
either endpoint. With $H'=H(U')$, $H=H(U)$,
$$
 e^{\mathrm i r H'}-e^{\mathrm i r H}
   =\mathrm i\int_0^r e^{\mathrm i(r-s)H'}(H'-H)e^{\mathrm i sH}\,ds .
$$
The left exponential is unitary. The right column is fixed.
Fourier inversion of $f$ uses
$\int |r\widehat f(r)|\,dr<\infty$, hence
$\mathbb E_z\|(A(U')-A(U))\phi\|\le C\sigma\|\phi\|/L$.
In the resolvent difference the right column
$t(A(U)\pm\mathrm i t)^{-1}\psi$ has norm at most one and
the left resolvent has norm at most $1/t$. This proves (1)
without taking the largest displacement on the torus.

Write $F(U)=\langle v(U),B_t(U)w(U)\rangle$.
For the fixed line $x$ and $|u|\le2$ put $U^u=\Phi_{x,u}U$.
The two actions along the same Pauli axis commute and
preserve the exterior, including the good sets. Thus (1)
applies to the displacements starting at $U^u$ as well.
Using (1) at both endpoints of rotation (3) gives
$$
  |\mathbb E_m F(U^u)-\mathbb E_m F(U)|
    \le C(\sigma+\sigma/(Lt)+\beta^{-1/32}\ell^{20})
    \le C'\ell^{20}\beta^{-7/256}.                                 \tag{2}
$$

## 2. The actual operator change on one line

We now compare operators without the auxiliary noise. For all
large $\beta$, $H(U^u)-H(U)$ has norm at most $C/L$, supported
at both ends on vertices of the designated interval, by
(2) of rotation. The Wilson gap before rotation is $1/\sqrt2$.
The rotated kernel still has gap at least $1/2$ and its norm
is at most seven by the unitary stencil. In particular both
matrix functions use the exact sign.

Let $R=\lfloor\beta^{1/8}\rfloor$ and take the tube of graph
distance at most $2R$ from the interval vertices. With
probability at least $1-C\ell^{33}\beta^{-9/16}$ the following
holds everywhere on the tube:
$$
                                W\le R^{-2}.                         \tag{3}
$$
In fact, for one plaquette the fundamental chord exceeding
$c R^{-2}$ has probability at most
$C R^4\ell^{33}\beta^{-5/2}$ by [translated tails (2)–(3)](overlap_path_law_dec20.md),
blob **698dcb137b2e6f448a3fdbe443518aade689e764**.
Take its length one and threshold $c^2\beta R^{-4}$ there,
then use translation invariance, absorbing the exceptional
probability. The adjoint chord is at most twice the
fundamental chord. There are at most $C L R^3$ faces in
the enlarged tube, including the extra four steps for $W$.
The exponent is $17/16+7/8-5/2=-9/16$.
On (3) each designated bond is good, since the bond itself
is within a vanishing chord of all six staple centers.

For a unit column $\phi$ let $\psi=t(A\pm\mathrm i t)^{-1}\phi$.
We have $\|\psi\|\le1$ and $\|D\psi\|\le t$. Choose $\chi$ equal
to one through distance $R$, decreasing linearly to zero at
$2R$. For the physical $D$, $[D,\chi]$ has norm at most $C/R$.
Indeed [projection §2](overlap_thermal_rows_projection_dec23.md)
gives exponential decay by the binomial sign series. Multiply
the kernel by the distance divided by $R$ and sum at each end.
With $y=\chi\psi$, (1) of the target and (3) give
$$
        \|Dy\|\le t+C/R,\qquad \|(1-T_\nu)y\|\le C/R .
$$
Choose a transverse axis $\nu$. Denote by $a_j$ the norm of
$y$ in its entire transverse-coordinate slice $j$. The unitary
shift gives $\sum_{j\ {\rm slices}}(a_{j+1}-a_j)^2\le C/R^2$.
Starting at a slice with $a_j^2\le1/N$ and telescoping the
squares, Cauchy–Schwarz gives $\sup_j a_j^2\le1/N+2C/R$.
Hence the norm of $\psi$ within distance
$h=\lceil\ell^2\rceil<R$ of the interval is at most
$C\sqrt{h/R}$. This is uniform in $\phi$.

On fixed disjoint contours enclosing the positive and negative
Wilson bands $[1/2,7]$ and $[-7,-1/2]$, each Wilson resolvent
has norm bounded by a constant. The norm from outside the
$h$-tube to the interval is at most $C e^{-c h}$. To check
this last bound, conjugate the stencil by the diagonal
exponential of $-c$ times distance to the interval. The
change has norm at most $C(e^c-1)$ by the eight hops, so
the conjugated resolvent remains bounded for small fixed $c$.
Remove the weights at both ends. Apply the contour formula
for the two signs, using the resolvent difference with
$H(U^u)-H(U)$ between them. On (3) this proves
$$
  \|(A(U^u)-A(U))\psi\|
        \le C L^{-1}(\sqrt{h/R}+e^{-ch}).
$$
Use the two resolvent identities in §1 at mass parameter $t$
and the trivial bound two on the complement of (3). Consequently
$$
 \boxed{\displaystyle
  \mathbb E_m\|B_t(U^u)-B_t(U)\|
    \le C\left(\frac{\ell}{Lt\,\beta^{1/16}}
                    +\ell^{33}\beta^{-9/16}\right).}                \tag{4}
$$
Here the norm is the full operator norm. No independence of
$B_t$ and the transports is assumed.

## 3. One unpaired passage

Suppose every path of $v$ on its nonzero sites uses the
whole designated interval once, and no path of $w$ on its
nonzero sites uses any of these bonds. There is no restriction
on other axial lines beyond the path lengths in §1. Then
$$
 \boxed{\displaystyle
   |\mathbb E_m\langle v,B_t w\rangle|
         \le C\ell^{20}\beta^{-7/256}\|v\|\,\|w\|.}                 \tag{5}
$$
For nonzero columns rescale each to norm one. Use (2)
separately for the three Pauli axes at $u=\pi/2$, and include
the identity. By (4) restore $B_t(U)$ inside all four readings.
The resulting error is bounded by the right side of (5),
since $1/16-1/256=15/256$. On (3) the four possible endpoint
multipliers are $1,\mathrm i\sigma_1,\mathrm i\sigma_2,
\mathrm i\sigma_3$. Their adjoint rotations sum to zero.
The same holds for the transposes. The interval occurs once,
so the four readings with the restored operator add to zero,
including with the original spin signs. Outside (3) pay its
failure probability. This proves (5), with no substitution
in the action, mass, denominator or final rows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
