# Shrinking physical valence masses, bare contacts and separated coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap D02 at C14, C18, D01,
D03–D04 and E10. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December UTC. Keep [the massless action and denominator](overlap_valence_target_dec23.md)
and [the two cell estimates](overlap_valence_cells_dec23.md).

## 1. One four-space sequence

Use the [fixed-distance Ward prescription](fixed_distance_ward_volume.md),
blob **de226220e090f1900c02f9c4ab9d61177ef32bfa**.
With integer $i\to\infty$ take the expanding diagonal
$$
 a=(32\cdot3^i)^{-1},\quad
 N=32\cdot3^{2i},\quad
 \beta=\frac{3}{\pi^2}\log(1/a)+\xi\exp[-N^8] .
$$
Use one of its allowed $\xi$ for all cutoffs. Its finite two-spin
fit is zero at zero bare mass. The physical side $aN=3^i$
diverges, $\beta/\log N$ stays in a compact positive interval
and the spin seam can be put outside every fixed test box.
Write $\ell=1+\log\beta$, $\kappa=1/100000$. For each marked
row use a possibly different
$$
             m_j=a\mu_j,\qquad \ell^{-1}\le\mu_j\le1 .
$$
In particular all physical valence masses may go to zero on
one common sequence. Eventually $N^{-1}\le m_j\le N^{-1/3}$.

Use any common ternary width $b$ dividing $N/32$ with $ab\le1$.
The physical test row for an equation is $(ab)^{3/2} f(abX)$
and for a gluino $(ab)^{5/2} f(abX)$ at a retained site $X$.
With the quadrature norm
$$
              M_f=\left((ab)^4
                   \sum_{\substack{X\\\mathrm{retained\ sites}}}
                            \|f(abX)\|^2\right)^{1/2}
$$
their counting norms are $(ab)^{-1/2}M_f$ and
$(ab)^{1/2}M_f$, respectively. First take $M_f=1$, putting
the deterministic unit counting rows into $u_i$ for equation
tags and $v_j$ for gluino tags. Restore each $M_f$ by
multilinearity. The same results hold for arbitrary deterministic
unit rows at these dilations.

Keep the [equation tags and full quadratic subtraction (1)](physical_gluino_equation_contacts.md),
blob **300320df98048a49fc8316a4abe5372381745765**, followed by
the [marked and bare rows with all their block noise](conditional_valence_blocking.md).
In order before physical testing these use
$\sqrt b\,Q_bD\lambda$ and the mean $b^{-1/2}Q_b V_j\lambda$,
where $V_j=D D_{m_j}^{-1}$ on marked rows, $V_j=1$ on bare rows.
The noise covariance in ordered fields is $-c_b C^{-1}$,
$c_b=(1-b^{-1})/2$. Use coefficients of the **odd source
exponential** as in the equation calculation. This gives
the opposite sign to the field covariance on each pair.

For $k$ equation and $l$ gluino tags allow the following lists.

* For $k\ge l$ there is no restriction on the bare rows.
* For $k<l$ require the bare rows to have one common Weyl
  chirality and either at most three bare rows or $l-k\le3$.

An arbitrary bounded gauge spectator may multiply the result.
In particular the bounds below do not require the spectator
to avoid any slab.

## 2. The original polynomial

At invertible fields the coefficient divided by the vacuum
density is the Pfaffian of the skew matrix in equation-first
order. Its equation block is zero. Its mixed entry and the
entry on two gluino tags that remain after pairing the equations
are, respectively,
$$
 \begin{aligned}
  &u_i Q_b V_j Q_b^T C^{-1} v_j^T,\\
  &v_i\left[ab\,c_b\,1+a Q_b T_{ij} Q_b^T\right] C^{-1}v_j^T,\\
  T_{ij}&=\begin{cases}
       1&\text{two bare rows of the common chirality},\\
       D_{m_i}^{-1}V_j&\text{row }i\text{ marked},\\
       D_{m_j}^{-1}&\text{only row }j\text{ marked}.
          \end{cases}
 \end{aligned}                                                       \tag{1}
$$
In the unrestricted $k\ge l$ case no second entry is used.
Use $D^T C=CD$ and $D^{-1}-1$ reversing chirality for the
first case. For the other two, move the right multiplier across
the charge pairing and cancel one $D$. The displayed $T_{ij}$
is symmetric in the two row labels wherever used, including
two distinct masses. The spin-trivial block coisometry commutes
through the charge form. The factors of $a,b$ are the products
of the two row dilations and the mean or noise weights.

To justify the identity before division, contract the equations
first as in [ordered equations (9)–(10)](ordered_physical_edge_equations.md),
blob **1e77f5a6ad3302cd3fa3fa78e171d5c94c016b5f**.
Hold the marked $V_j$ fixed in that polynomial argument.
The mixed block now includes $V_j$. The chosen $k$ partners
in their original order give the signed determinant of those
columns times the undivided polynomial on the remaining $l-k$
rows. In particular there is no contribution at $k>l$.
At any singular field the [kernel dimension and saturation
argument](physical_valence_rows.md) leaves at least four
kernel coordinates. No marked mean can supply one, and
noise terms supply none. In each remaining product at most
three bare means are available. Thus the **undivided**
coefficient vanishes there. This proves the use of the
$\mathbb P_0$ integral of (1) for the whole list. No inverse
has been used on a zero of the vacuum. Odd total degrees
vanish identically.

## 3. Fine widths and all contact diagonals

For $b\le\beta^{3/4}$, even $k+l=2h>0$, the coefficient
above differs in absolute first moment under $\mathbb P_0$
from
$$
 \boxed{\displaystyle
        \mathbf1_{k=l}(-1)^{k(k-1)/2}
                \det[(u_i C^{-1}v_j^T)_{1\le i,j\le k}]}             \tag{2}
$$
by at most
$$
        C_h(1+\ell)^h
          \left(ab+a+\ell\beta^{-\kappa/2}+N^{-1/6}\right)
                    \longrightarrow0 .                             \tag{3}
$$
The rectangular case in (2) means zero without taking any
determinant. The empty coefficient has value one.
Thus the same bound holds for the error in the **undivided**
gauge density integrated in absolute value relative to $Z_0$,
including arbitrary gauge tests of modulus at most one.

Indeed for the marked mixed block use cells (4) on $1-V_j$.
For each marked pair multiply by $a$, so the nontrivial factor
is $\mu_i^{-1} R_{m_i}V_j$ or $\mu_j^{-1}R_{m_j}$.
Use cells (4) on the left row and the norm of $V_j$ on the
right. This costs at most
$C\ell(\ell\beta^{-\kappa/2}+N^{-1/6})$ in first moment.
The bare common-chirality part costs $a$ and the noise at
most $ab/2$. Every pair is bounded pointwise by $C(1+\ell)$.
Telescope each product of $h$ pairs, at most $(2h-1)!!$
products, obtaining (3). The only remaining pairs are mixed
ones with $V_j$ replaced by one. Their ordered Pfaffian is (2).

## 4. Long cells and physical separation

For $b\ge\beta^2$ use cells (2)–(3) separately on $V_j$ and
the contractions $R_{m_i}V_j$ or $R_{m_j}$ in (1), before
the factor $\mu^{-1}$. For each such matrix replace its
compression by the site-diagonal spin average of cells §1.
Leave the noise and every identity in (1) unchanged.
Then the full Pfaffian differs from this comparison Pfaffian
in absolute first moment by at most
$$
               \boxed{\displaystyle
                  C_h(1+\ell)^h\beta^{-1/108}\ell^{80/27}.}           \tag{4}
$$
In assembling the comparison use the same expression for
both orders of a marked pair, since the two rational functions
of $D$ agree. Charge transposition, real spin-trivial transport
and partial color trace preserve the skew relation. Equivalently
define the lower entries by antisymmetry. The comparison
Pfaffian is averaged **after** taking its products at the
same gauge field. Equation (4) uses just one error in each
term of the telescoping sum and the uniform bounds on the
remaining factors. Every matrix used transforms covariantly
under fine gauge changes.

If the supports of an odd number of the rows are disjoint
as a group from all remaining row supports on this grid,
the comparison is zero. Indeed the matrix splits into
two odd skew blocks. Thus (4) gives vanishing in the original
vacuum units for this entire coefficient, with arbitrary
bounded gauge spectators. This includes two distinct cells
with opposite chiralities and, for instance, four marked
rows in four disjoint physical regions. It also allows an
odd group with arbitrary collisions **inside** it and any
collisions in the remaining group. At a fixed number of
sites the block version of cells (1) allows bounded
gauge-dependent row coefficients as well.

In particular the conclusions apply at fixed physical block
width $ab=1/32$, and at width tending to zero with
$\beta^2\le b\le a^{-1}$. No identification of the residual
spin matrices as $m_j\downarrow0$ has been made. The full
even-group coefficient need not vanish by this argument.
For $\beta^{3/4}<b<\beta^2$ neither (3) nor (4) is asserted.

## 5. Joint smooth tests

On a fixed compact physical box the norms $M_f$ for each
smooth test are bounded by a box constant times its supremum.
For a joint test of all $2h$ positions use a larger periodic
box, extending the test by zero, and fixed one-row cutoffs.
The sum of absolute Fourier coefficients is bounded by a
box constant times its $C^{8h+2}$ norm, by integration by parts
in a largest frequency component. The counting norms of the
cutoff plane waves have a common bound. Thus (3) extends to
joint tests with this seminorm. For (4) use a finite cover
by rectangles retaining the specified disjoint groups
and cutoffs supported in the corresponding one-row boxes.
A positive distance between groups suffices, with constants
depending on this distance and the support. These arguments
allow a spectator depending on the links, fixed for the sum
over the tested positions. They do not give a bound uniform
over arbitrary link-dependent functions of the entire tuple
of positions inside that sum.

With $b\le\beta^{3/4}$, the mixed contacts of (2) use one
volume $(ab)^4$ per pair. They converge by quadrature at
every fixed order on the sequence in §1. The scalar for a
single pair with tests $f,g$ is
$$
                       \int_{\mathbb R^4} f(X) C^{-1}g(X)^T\,d^4X .
$$
With a varying bounded gauge spectator (2) still multiplies
its actual vacuum expectation, whose limit must be justified
separately. These limits do not commute a bare four-row
saturation with the valence limit. In particular the four
unmodified rows excluded in §1 can supply four kernel
coordinates. The proof never divides a marked estimate by
a vanishing bare Pfaffian.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
