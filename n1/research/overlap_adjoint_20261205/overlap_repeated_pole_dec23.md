# A two-breaking pole with the actual differentiated half overlap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the thermal law, coupling and masses](overlap_repeated_target_dec23.md).
Here $\mathbb E_m$ denotes integration in the original gauge
probability including the full positive mass-$m$ Pfaffian.
Keep terminal multiplier one. No breaking counterterms are used.

## 1. Ordered coefficient

Fix one external orthonormal color $i$, an increasing plane $p$,
and a unit spinor $u$. Use $v=\gamma^p u$ for the corresponding
unit output spinor. Let $\mathcal Ju=\mathrm{spinJ}\,\overline u$
in the [actual donor frame](measure_and_chiral.md).
For real compactly supported smooth $f$ and $\chi$, with $\chi$
equal to one near the support of $f$, use the ordered fields
$$
\begin{aligned}
 E_u(f)&=a^{3/2}\sum_{y\ {\rm sites}}
               f(ay)u^T C(R_y D_m\lambda(y))^i,\\
 B_v(\chi)&=a^{-1/2}\sum_{x\ {\rm sites}}
                    \chi(ax)v^\dagger B(x)/g,\\
 F(f)&=a^2\sum_{z\ {\rm sites}} f(az)(R_z F_p(z))^i/g .
\end{aligned}                                                       \tag{1}
$$
Apply $D_m$ before site evaluation and keep the exact simultaneous
equation correction. $E_u$ denotes an equation, not the gauge
force $E_\mu$. Take $K_m(p)$ from
[the one-breaking residue (2)–(4)](overlap_edge_pole_dec23.md)
and $K(p,p;0)$ from [the clover covariance (1)–(3)](overlap_edge_clovers_dec23.md).
Uniformly for $\beta^{-1/4}\le m\le1$,
$$
 \boxed{\displaystyle
 -a^2\operatorname{Re}\langle E_u E_{\mathcal Ju}
                   B_v B_{\mathcal Jv}\rangle_m
   \ \ge\ \frac{4K_m(p)^2}{K(p,p;0)}
           \int_{\mathbb R^4}f(X)^2\,d^4X-o(1).}                   \tag{2}
$$
In particular $K_m(p)>1/18$ and $0<K(p,p;0)<1/2$ give
a lower limit at least $2\int f^2/81$. The diagnostic factor
$a^2$ in (2) leaves the physical fields (1) unchanged.

## 2. A positive term and the crossed terms

At fixed links write $[\,\cdot\,]_m$ for the normalized Berezin
pairing using $G=-D_m^{-1}C^{-1}$. This is well-defined on the
positive gauge support. Let $d_u$ be the left odd derivative
sending $\lambda(y)$ to $-a^{3/2}f(ay)R_y^T e_i\,u$, with $e_i$
the chosen basis color. This is precisely the equation-first
pairing in (1) since $D_m G=-C^{-1}$. Put
$$
                   X(v,u)=a[d_u B_v(\chi)]_m .
$$
The coefficient of two equations against $AB'$ with
$A=B_v(\chi)$ and $B'=B_{\mathcal Jv}(\chi)$ is that of
$-d_wd_u(AB')$, $w=\mathcal Ju$. Indeed the first equation
must pass the second one, their mutual pairing already having
been removed. Before that overall minus,
$$
 d_wd_u(AB')=(d_uA)(d_wB')-(d_wA)(d_uB')
                        +(d_wd_uA)B'+A(d_wd_uB') .                 \tag{3}
$$
The [spin identities](overlap_repeated_target_dec23.md) give
$J\bar J=-1$ and $J^T C J=\bar C$ for $J=\mathrm{spinJ}$.
In particular $G=J\bar G J^T$ with the site and color identities
understood. All linear terms in
[the full breaking (1)](overlap_edge_defect_dec23.md)
intertwine $\mathcal J$, including both gauge forces, since the
real color derivatives and spin signs commute with it. For the
cubic the outer spinor intertwines and
$J^T C(\mathcal X D_m)J=\overline{C(\mathcal X D_m)}$ for each
real incident derivative $\mathcal X$. Thus
$X(\mathcal Jv,\mathcal Ju)=\overline{X(v,u)}$ and
$X(\mathcal Jv,u)=-\overline{X(v,\mathcal Ju)}$. In $a^2$
times the first two terms of (3), pairings confined to their
respective factors therefore give
$$
                       |X(v,u)|^2+|X(v,\mathcal Ju)|^2 .           \tag{4}
$$
No averaging of the separate factors has been made.

We bound the remaining terms directly with the exact massive
matrix. Remove the scalar site weights $a^{-1/2}$ and $a^{3/2}$
from $B_v$ and each $d_u$ respectively, retaining $\chi,f$,
all transports, and the divisor $g$ in $B/g$. With two derivatives,
two breaking fields and the prefactor $a^2$, the net power is
$a^4$. The following coefficient bounds are for these unweighted
sums. Their spin-color dimensions are fixed.

* The cubic kernel in $B/g$ has factor $-g/4$. One site is $x$
  and the other two sites $y,z$ have an absolute coefficient
  bounded by $Cg\exp[-c(|y-x|+|z-x|)]$ in lattice graph distance,
  by [the marked kernel (1)](overlap_edge_segments_dec23.md).
  This follows by taking half the path length for each distance
  from the incident mark, allowing one extra step. A hit merely
  inserts a bounded covector. With one hit let $M$ denote the
  residual two-slot coefficient matrix summed in all anchors.
  Its absolute entry sum is at most $Cg a^{-4}$, and its largest
  row or column sum is at most $Cg$. Thus
  $\|M\|_{\rm HS}\le Cg a^{-2}$. With two hits the one-slot
  coefficient vector has Euclidean norm at most $Cg a^{-2}$
  by the same total sum and supremum estimates. With no hits
  and one internal pairing the coefficient vector has norm
  at most $Cg a^{-2}/m$, since every entry of $G$ has modulus
  at most $1/m$. These estimates include each choice of the
  hit slots and the three internal contractions.
* The unhit linear coefficient vector has root mean squared
  Euclidean norm at most $Ca^{-2}$. For $2\gamma(F) D_m/g$
  use $\|D_m\|\le1$ and the bounded second moment of $F/g$ at
  a site by clover (3), translation invariance and nonnegative
  squares. The current difference uses two shifts of these
  clovers with bounded coefficients. In $E_\mu/g$ the action
  contribution per face is bounded by $C\sqrt{\beta E_f}$,
  where $E_f$ is its gauge deficit, by the elementary
  quaternion derivative and $g^2=4/\beta$. Its squared mean
  is bounded by clover §1, applied to the translated mean of
  $\beta E_f$. The convolution contribution is $g/2$ times a
  sum of first logarithmic derivatives, with bounded second
  moments by [inverse margin (7)](overlap_exponential_collar_dec23.md).
  The squared site weights of $\chi$ sum to at most $C a^{-4}$.

In the first two terms of (3) a crossed contraction requires
two residual bilinears and two edges between them. Each term
has absolute value after the $a^4$ factor at most
$a^4\|M_1\|_{\rm HS}\|M_2\|_{\rm HS}\|G\|^2\le C g^2/m^2$
by the Hilbert–Schmidt trace inequality, with transposes as
required. Each final term of (3) has one crossed edge from
the twice-hit cubic to the other linear or internally paired
factor. Its expected absolute size is bounded by
$$
             C a^4(g a^{-2})m^{-1}a^{-2}(1+g/m)
                \le C(g/m+g^2/m^2)\longrightarrow0.                \tag{5}
$$
Here $g/m\le2\beta^{-1/4}$. These are bounds on contractions of
the summed coefficient tensors. Replacing $G$ by entrywise
absolute values before taking its operator norm would not
justify (5).

## 3. Testing the original common measure

Now (3)–(5) give the left side of (2) equal to the expectation
of (4) up to $o(1)$. The one-breaking residue with $v^\dagger
\gamma^p u=1$ and the two transported clovers of
[placements (3)](overlap_edge_placements_dec23.md) give
$$
 \mathbb E_m[X(v,u)F(f)]=-2K_m(p)\int f^2+o(1),\qquad
 \mathbb E_m[F(f)^2]=K(p,p;0)\int f^2+o(1).
$$
For nonzero $f$, Cauchy–Schwarz in this gauge probability gives
(2), using that $K_m(p)$ is uniformly bounded. For $f=0$ the
claim is immediate. This proof does not divide by a vanishing
massless density or take the massless limit of $G$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
