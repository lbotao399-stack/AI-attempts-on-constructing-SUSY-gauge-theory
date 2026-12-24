# An unmodified physical current against rows with many distinct roots

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18, D01.2 and E10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Continue [the two current blocks (1)](overlap_current_split_joint_dec24.md)
at **7738c06fd1f1cd810cea72fc3a35c891d8393c2f**.
Here there is a direct estimate on the original mixed
propagator, with **no** spectral deletion or Taylor operation.
Use the same $\ell=1+\log\beta$, all $i\ge j+c_0$ and
the original common sea mass in $[a/\sqrt\ell,1]$.
For the exact equation contact take even $m=0$.

## 1. Root weights

Use the [root columns](overlap_joint_roots_dec24.md).
At each ternary width $n\le N/32$, on the cell rooted
at $X$, a unit column $v_{n,X}$ has values
$n^{-2}R_x^T f_{n,X}(x)$ for deterministic spin-color
data of norm at most one. Here $R_x$ is the prescribed
signed adjoint transport from $x$ to $X$. Distinct
cells at a given width form a partition. For
$v_i=\sum_{n,X} w_{i,n,X} v_{i,n,X}$ retain the original
square-sum constraint and, in ordinary retained rows,
the original noise constraint. The index pair in this
sum ranges over the widths and roots just specified.
Write
$$
       d_i=a^{-2}\sum_{n\ {\rm widths}}\max_{X\ {\rm roots}}
                                             |w_{i,n,X}|.
$$
For unit physical supremum data on a single actual
retained level the coefficients have modulus at most
$(an)^2$, so $d_i\le n^2$. At $n=1$ the paths are
empty and $d_i\le1$. A bounded root weight here is a
restriction on the **individual** source chosen from
the full test of the joint calculation. It does not
hold for general unit data at fixed positive physical
cell width.

Take a physical current $j$ with column $v_j$ in
the [projection theorem](overlap_current_flow_projection_dec24.md)
or a fixed sum with the spin matrices there. Use a
unit $C^1$ current profile. With the first tag ordinary
or an equation respectively, define the fine left-source
entries
$$
     T_{ij}=a^{-1}v_i^T D_m^{-1} C^{-1}v_j,\qquad
     B_{ij}=a^{-2}v_i^T C^{-1}v_j .
$$
The first is only used at positive mass. The second
is extracted algebraically with the equation first,
even on the singular sectors as an exponential factor
in the undivided integral. For fixed $1\le p<\infty$,
$$
 \boxed{\begin{aligned}
      \|T_{ij}\|_{L^p(\mathbb P_m)}
               &\le C_p d_i\ell^C\beta^{-1},\\
      \|B_{ij}\|_{L^p(\mathbb P_m)}&\le C_p d_i .
 \end{aligned}}                                                     \tag{1}
$$
The bound on $T_{ij}$ also holds on inserting between
$v_i^T$ and $D_m^{-1}$ any gauge-covariant spectral
multiplier of $|D|$ of operator norm at most one,
including a sharp cutoff. This assertion concerns
individual multipliers, with no supremum over their
choices after observing a noninvariant row.

For a proof, write $O_x$ for the adjoint of an independent
Haar rotation at each site, and $O$ for the diagonal
action. At fixed links the current transforms by $O$,
as does a column $z$ formed from it by the inverse and
charge in (1) or by the charge alone. Remove this same
$O$ from the rotated first column. Its data are now
$O_X^T f_{i,n,X}(x)$ since the transformations along
the path telescope. Thus the sum in the pairing with
$z$ is a sum of independent centered scalars indexed
by $X$, grouping **all** terms at the same root.
At root $X$ its absolute value is bounded by
$$
      b_X=\sum_{n\ {\rm widths\ at}\ X}
                   |w_{i,n,X}|\,\|\mathbf1_{\mathrm{cell}(n,X)}z\|_2 .
$$
Each unit column has norm at most one. By the triangle
inequality on the root list and the partition at each
width,
$$
       \left(\sum_{X\ {\rm roots}}b_X^2\right)^{1/2}
                            \le a^2 d_i\|z\|_2 .
$$
The real and imaginary parts have the usual bounded
independent sum estimate. In detail, for either part
the exponential moment at parameter $u$ is bounded by
$\prod_X\cosh(u b_X)\le\exp(u^2\sum_X b_X^2/2)$ by
convexity and centering. The product and sum here run
over the distinct roots. Integrating the tail gives an
$L^p$ norm on the rotations bounded by
$C\sqrt p\,a^2 d_i\|z\|_2$.

The conditional bound on the inverse term after including
the physical weight is therefore
$$
  C\sqrt p\,d_i\left[
        (a/m)\|\Pi_{\beta^{-1/2}} C^{-1}v_j\|_2
                    +a\sqrt\beta\,\|v_j\|_2\right].                 \tag{2}
$$
For the contact it is $C\sqrt p\,d_i\|v_j\|_2$.
The law is unchanged on averaging the rotations.
Use the two powers of the height in the projection theorem,
[upper (1)](overlap_current_flow_upper_dec24.md) at one,
and $a/m\le\sqrt\ell$. This gives (1).
In particular for $n\le\beta^{1/2-\epsilon}$ on
one width, $\epsilon>0$ fixed, the unmodified mixed
current–ordinary contraction tends to zero even at
$m=a/\sqrt\ell$.

## 2. A second-moment estimate for arbitrary square-summable data

For $p=2$ there is an alternative to the maximum-weight
condition. Take $C^4$ current profiles with fixed support.
Translate the physical test by a physical vector $Y$
inside a fixed small box of translations preserving
the support margin. For
$z=D_m^{-1}C^{-1}v_j$ with the optional spectral multiplier
in §1 take translation-covariant multipliers only for
this estimate. At every site $x$,
$$
 \begin{aligned}
 \mathbb E_m |z(x)|^2
      &\le C a^4\ell^C\big(m^{-2}\beta^{-2}+\beta\big),\\
 \mathbb E_m |C^{-1}v_j(x)|^2&\le C a^4 .
 \end{aligned}                                                       \tag{3}
$$
Indeed for the continuous translation parameter use
the Sobolev bound of the supremum by the $H^3$ norm
on a slightly larger four-dimensional box, applying
a fixed smooth cutoff in that variable. By the
projection theorem on the first three test derivatives
and upper (1), the expectation of the sum over sites
of these squared suprema is bounded by
$C\ell^C(m^{-2}\beta^{-2}+\beta)$ and $C$, respectively.
At a specified $x$ translate the original field and
profile by every lattice offset in the smaller box,
restoring the thermal seam by site signs. The same
expected squared value now occurs at each translated
site for its own translated profile. All those values
are bounded by the sum just estimated and there are at
least $c a^{-4}$ distinct translated sites. This proves
(3) without a factor of the ambient period.

Use (3) on each cell before taking the triangle inequality
in the joint root and gauge square norm. Each cell has
$n^4$ sites, so (1) at $p=2$ holds also with
$$
        d_i'=\sum_{n\ {\rm widths}} n^2
              \left(\sum_{X\ {\rm roots}} |w_{i,n,X}|^2\right)^{1/2}
                                                                    \tag{4}
$$
in place of $d_i$. In particular **arbitrary** unit
square sums through widths $n\le H$ have $d_i'\le C H^2$
by Cauchy–Schwarz and the ternary geometric series.
No supremum on each root is used in this last case.

## 3. Every current degree in these two blocks

Use the radius norm of [entire §1](overlap_current_split_entire_dec24.md)
and its unit $C^{40}$ profiles. Take $d_i\le1$ on
equations and $d_i\le\beta^{1-\epsilon}$ on ordinary
tags, with $0<\epsilon\le1$ fixed. Keep the quadratic
$B$ of all equation–current entries and write $T$
for all ordinary–current entries, always with their
left-source signs. Then
$$
 \boxed{\displaystyle
       \|e^{\pm B}\|_{r,p}\le C_{p,R},\qquad
       \|e^{\pm T}-1\|_{r,p}
                    \le C_{p,R,\epsilon}\ell^C\beta^{-\epsilon}.}   \tag{5}
$$
The first holds by itself for $0\le m\le1$. Both
hold for any $p\ge1$ fixed and every finite $R$.
Here $T$ is unmarked. The same proof allows a single
common spectral multiplier as in §1, without claiming
total variation over independent spectral markings.
The constants are uniform in the number of tags,
widths and ambient period.

For the contact in (5) the column norm in (2) with
no inverse has $L^u(\mathbb P_m)$ bound $C\sqrt u$
for all $u\ge2$, by the argument following
[joint (3)](overlap_current_split_joint_dec24.md).
To ensure **all radii**, we bound the exceptional
part of both exponentials directly instead of using
a product of these two moment estimates. Take the
event of entire (2), intersected with the event
of [upper (3)](overlap_current_flow_upper_dec24.md).
These events are gauge invariant since the initial
folded tests, rectangle chords and projections are
covariant in their appropriate local frames. Their
combined failure probability is at most $Ce^{-c\beta}$.
On the event the bounds after taking the rotation
moment of order $u$ are
$$
                 C\sqrt u,\qquad
                C\sqrt u\,\ell^C\beta^{-\epsilon}
$$
for a single $B,T$ entry, by (2) and entire (2).
In degree $2l>0$ of an exponential use Hölder in the
rotations with $u=pl$ on $l$ entries. Integrate the
remaining gauge field on the good event. After the
sum on the radii this costs at most
$$
           (C R^2\sqrt{pl})^l/l!
$$
with the additional factor $(\ell^C\beta^{-\epsilon})^l$
for $T$. The series converges by the factorial and
has the asserted bounds.

On the complementary event replace the two entry
prices, apart from $\sqrt u$, by a common $C\beta^2$
using the deterministic current norm in (2).
In the current argument retain only the Fourier modes
through $D=\lceil\beta^{1/8}\rceil$ with a smooth
cutoff, as in entire §2. The tail in supremum norm
is at most $C D^{-36}$. Hence the entry prices without
$\sqrt u$ on the discarded part cost at most
$C\beta^2 D^{-36}\le C$. The retained part, linear
in one current variable, vanishes in powers above
$C D^4$ by its rank on that side. Use the same Hölder
calculation on each of the two exponentials, with
$2p$ in place of $p$. The first costs at most
$\exp(C_{p,R}\sqrt\beta\,\ell)$ by truncation and the
second at most $C_{p,R}$ by the factorial series.
Each good or bad indicator is outside the rotation
integral, so the bad portion gains $C e^{-c\beta/p}$
in the product bound. This proves (5) with the
supremum over deterministic lists after the norm.

Consequently the current–ordinary block for these tags
needs no subtraction at the common vanishing physical
mass. Taking it out of the **unmodified** product loses
a vanishing error in the absolute exterior norm whenever
the other factors are bounded in all these moments.
The unrestricted current–current block still requires
an estimate. A transported tag with a single fixed
physical anchor does not satisfy the root bound used here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
