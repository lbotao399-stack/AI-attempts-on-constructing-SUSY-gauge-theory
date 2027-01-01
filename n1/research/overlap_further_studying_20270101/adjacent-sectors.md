# A signed current comparison between every two adjacent sectors

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the massless AP selection, the
hypotheses of [Cubic row](cubic-row.md), [Charge on a source](charge-source.md)
and [Bare calibration](bare-calibration.md), and their ordered limits.
The finite identities in §1 are independent of the limiting assumptions.

## 1. Which integral supplies each term?

Keep the measurement space $D$, the radial interior test $b$, shell
$J_i$, raw cubic $x_{2,i}$ and single coefficient row $c_N$ of
Cubic row (1). Fix a box outside this whole experiment with a margin.
For a smooth test $f$ in the box use
\[
 T_k=Z_N(f)^{2k}/(2k)!,\qquad Z_N=S_{-,N}^{\rm uv},\qquad
 A_k=\omega_{-k}(T_k),\qquad A_0=1 .
\]
Here the power is centered as **one list**, including repeated sites.
Use $\omega_j$ for $\nu=4j$ divided by the original massless vacuum.
Use the reflected charge convention of [Three spinors](three-spinors.md).
Write $P$ for two $Z_N$ insertions on separated unit-integral fixed
bumps inside the shell, in a separate measurement replacing the
odd interior and the shell. Define
\[
 \begin{aligned}
 P_k&=\omega_{-k-1}(P T_k),\\
 B_k(u)&=\omega_{-k}\big((J A^{(+1)}_N)(u)\,T_k\big),\\
 L_k&=\tfrac12\sum_{i,o} b(ao)\,
             \omega_{-k-1}(J_i x_{2,i}(o) T_k),\\
 J_k&=B_k+L_k c_N,\qquad R_k(u)=P_k-J_k u .                         \tag{1}
 \end{aligned}
\]
$A^{(+1)}_N$ denotes the integer-charge $+1$ interior column.
$J_k$ is the full shell measurement, a row on $D$. $R_k$ in this
note is a difference of readings, distinct from a sector mass
coefficient. The same addition to the two readings cancels in it.

In fact $T_k$ has centered charge $-4k$. The two possibilities
for the interior are $+1,-3$ and the current has charge $-1$.
Thus (1) follows from [Signed charge (1)](signed-charge.md)
and the invariant tensor calculation **on the input** of Cubic row.
No rotational average of $T_k$ is made. Retain every centered
deletion in $B_k$. In $P_k,L_k$ and $A_k$ only the highest
ordinary monomials saturate the index. Extra modes give zero there.

In particular, let $T_k^{\rm raw}$ be the highest ordinary polynomial.
The cubic reading has the exact density formula
\[
 L_k=g_{\rm bare}^2\sum_o b(ao)\,\omega_{-k-1}(W_o T_k^{\rm raw})
       +\tfrac12\sum_{i,o} b(ao)\int
                  R_{i,o;-k-1}\,x_{2,i}(o)\,T_k^{\rm raw}.           \tag{2}
\]
Use the local quartic $W_o$ of [Cubic link (1)](cubic-link.md)
and [Ward (2)](ward-density.md) with density $\rho_{-k-1}$,
actual current and positive spin parameter constant on the cubic
stencil. Indeed we can start with the highest polynomial **before**
integrating by parts. Its mass letters have zero bare variation.
The density term has not been projected to leading letter degree.
In the first term the weight on $W_o$ must stay inside the sum.
The translation simplification of [Cubic sector (4)](cubic-sector.md)
applies at $k=0$ but a fixed exterior mass profile breaks that argument.

## 2. Removing the contact without removing a sector

Use the same letter without subscript for the series in $z$,
e.g. $A=\sum_{k\ge0} A_k z^k$ and $\mathcal P=\sum P_k z^k$,
$\mathcal J=\sum J_k z^k$. Then coefficientwise
\[
          \boxed{\quad \mathcal P/A\longrightarrow \xi,\qquad
                        \mathcal J/A\longrightarrow0 .\quad}         \tag{3}
\]
Here $\xi$ is the separated square in the units of Bare calibration
(4), reflected. These are divisions at constant coefficient one,
including the *unsubtracted* lower-sector integrals. Thus all
coefficients of positive order in the two quotients vanish in the
limit. For example $J_2-A_1J_1+(A_1^2-A_2)J_0\to0$ with all
terms at the same regulator.

To prove this use $F=\int f$, $D_f=\int f^2$ without conjugation
and the nonnegative version $d_N$ of the quadratic vacuum
calibration in [Marginal mass §3](marginal-mass.md), measured in
the same units. Put $C=\sum_{j\ge0}\xi^jF^{2j}z^j/(2j)!$. Then
\[
   e^{-d_N D_f z}(A,\mathcal P,\mathcal J)
                    \longrightarrow (C,\xi C,0).                    \tag{4}
\]
Indeed the switch from the linear mass lift to the bare calibration
is a common scalar substitution at each cutoff. Under multiplication
of the mass by a positive factor $s_N$ the measured calibration
multiplies by $s_N^2$ exactly. Hence one makes the substitution
on already calibrated coefficients using the converging scalar
in Bare calibration, with no error proportional to $d_N$.
Apply Charge on a source (1) to the box with the shell and interior,
or the two inner masses, as exterior words. For $\mathcal P$ use
[Chiral contacts (1)](chiral-contacts.md) on the completed
mass word. The two extra masses are separated from all other
marks and each other. For $\mathcal J$ move the shell to enclose
also the exterior box, subtracting a flux around the box. The
outer flux vanishes in the vacuum and the box flux kills the
completed power by Charge on a source (2), for each spin component.
Equivalently one can move the mass profiles separately to disjoint
supports in the box by its (3) against the closed shell variation.
This proves (4), including on equation directions by separation.
Divide the calibrated series by its first member to prove (3).

For disjoint translates $g,g'$ of integral one, set
$f=(g+i g')/(1+i)$. Then $F=1,D_f=0$. At every fixed $k$
the actual single-sector integrals satisfy
\[
 A_k\longrightarrow\frac{\xi^k}{(2k)!},\qquad
 P_k,\ R_k(u)\longrightarrow\frac{\xi^{k+1}}{(2k)!},
 \qquad J_k\longrightarrow0 .                                      \tag{5}
\]
Here and below $u$ can vary in a bounded set since $D$ is fixed.
No division by an individual signed coefficient was used.

## 3. Direct estimation with real masses, even for a divergent contact

Let $f\ge0$ be nonzero. Then
\[
 \boxed{\quad \frac{P_k+P_0}{1+A_k},\
              \frac{R_k(u)+R_0(u)}{1+A_k}\longrightarrow\xi,
          \qquad\frac{\|J_k\|}{1+A_k}\longrightarrow0 .\quad}        \tag{6}
\]
If $\xi>0$, one can omit the order-zero additions in **all**
these fractions, using just the two adjacent sectors. This also
holds if $\liminf d_N>0$. There is no boundedness assumption on
the scalar contact or on the bare fluxes separately.

For the proof let $x=d_N D_f\ge0$ and
$p_k(x)=\sum_{j=0}^k x^{k-j} C_j/(k-j)!$, $C_j=[z^j]C$.
If $\epsilon_N$ is the largest error in (4) through $k$ then
\[
 |A_k-p_k(x)|+|P_k-\xi A_k|+\|J_k\|
          \le (3+\xi)\epsilon_N \sum_{h=0}^k x^h/h!.                \tag{7}
\]
Here $\xi\ge0$ by the oriented saturation of two separated
nonnegative masses. Consequently $1+p_k(x)\ge1+x^k/k!$
for $k>0$. This bounds $(1+x)^k$ from below up to a fixed
positive factor. The same bound holds with $1+A_k$ eventually.
If $C_k>0$ use $C_k+x^k/k!$ instead, and for $x$ bounded
away from zero just $x^k/k!$. This proves (6). One cannot
deduce $J_k\to0$ from (7) for positive $k$ with unbounded $x$.

Finally put $v_N=c_N^*/\|c_N\|$. By Cubic row (2) the norm
is $M^{3/2+o(1)}$ with $M$ the spacing ratio there. Thus
\[
 \frac{\|c_N\|}{1+A_k}
       \left|L_k+\frac{B_k v_N}{\|c_N\|}\right|\longrightarrow0 .
                                                                    \tag{8}
\]
This predicts the sum in (2) at index $-4(k+1)$ from the preceding
index and the known stencil row, with an error small even after
restoring the large row and dividing by $1+A_k$. For the complex
test of (5) the denominator in (8) can be dropped. These estimates
use the entire invariant input before imposing field equations.
They neither evaluate $\xi$ nor determine a lowering matrix on
the physical quotient. No increasing support or order is covered.

[Exact series tests](test_np_adjacent.py) include a divergent
quadratic contact, cancellation of two large signed terms and
the case $\xi=0$ with an empty sector.
