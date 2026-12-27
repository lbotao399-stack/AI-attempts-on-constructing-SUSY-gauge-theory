# Resolving a localized lattice insertion into fields, equations and a controlled remainder

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E11, E12.2, E13.2, E14.2, E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. In the donor
the different sites in (126.22) have a separation.
The estimates at coincident positions below use
the adjoint extension in Products, with all its
hypotheses.

* [Equations §§1–4, (1)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Columns §§1–4, (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Step §§1–2, (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Invariant fields §§1–5, (1)–(19)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Breaking §1 and (16)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Short §1 and Theorems 1, 3](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Return (1)](overlap_full_action_return_dec26.md)
  **b6feb990635d49475411435d7399f062e56ea721**.

## 1. Full profile coordinates

Use the common massless four-axis antiperiodic
Majorana adjoint overlap, periodic SU(2) links and
trivial center background, summing the undivided
coefficients over all sectors with the original
one vacuum. This calculation includes the raw
conditioning argument of OpenAI Dot
[§2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/929e094582508dafb64cd87407cc6f66133b8c20/n1/research/overlap_adjoint_20261205/np-direct-common-high-local-action-dec27.md)
**1bd5e2ec44fcee0f50d60d6c0bfb3c8c9e0f73e1**,
and the [normal derivatives in §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e52652c58679386a3af10526480e5b6f0ceb40de/n1/research/overlap_adjoint_20261205/np-arbitrary-current-profile-FE18-contacts-dec27.md)
**ebeeda131917775b741a65a833f7f022eb3bb0bd**.
We need a raw identity of ordered insertions including
the equations **before** they act on another product.

At period $d$ and cutoff $N$ use $a_s$ for the spacing,
$M_{i,s}=a_i/a_s$ and $M=M_{0,N}$. Let $A$ be a list
of positions with one designated position $0$. Use
an assigned weight $b$ in its parity, with no lower
restriction. Take a single admissible microscopic
occurrence $U_N$ linear in the whole test $\Phi$ of
these positions, with the original translation
covariance in its root frames, the supports including
their addresses and raw per-root norm bounded for
every $\epsilon>0$ by
$$
                         C_{\epsilon,A} M^{b-4+\epsilon}.            \tag{1}
$$
Use Columns §§1–3 with the needed test derivatives,
cover reserves and the full order of link derivatives
at each level. In (1) include a scalar extracted
from the occurrence at $N$ with its test addresses.
Additional diagonal scalar subtractions of arbitrary
size are kept separately. We do not assume
convergence of $U_N$ in this calculation.

For a point $x$ at position $0$ and relative
coordinates $u_i=x_i-x$ at the other positions put
$$
       g_\beta(x)=
        \left.\partial_u^\beta
           \Phi\big(x,(x+u_i)_{i\in A\setminus\{0\}}\big)
        \right|_{u=0},\qquad b_\beta=b-|\beta| .                    \tag{2}
$$
Use local lifts. The resulting profile carries
the total spin sign. At each top $b_\beta$
at least the lowest field dimension $w_0$ of
the parity, fix a complement to the separated
null directions of Equations Theorem 1 in
$\mathcal V_{b_\beta}$ of Short §1. At $3$ or
$7/2$ the null space is zero by Short Theorem 3.
Use fixed bases and the given physical references.

There is a decomposition in centered operator
coordinates
$$
   \boxed{\displaystyle
      U_N=\sum_{\substack{\beta\\ b_\beta\ge w_0}}
                 \mathcal D_N[a_{r_\beta}^4
                    \mathcal L_{N,r_\beta} c_{\beta,N}](g_\beta)
                  +R_N+G_N .}                                     \tag{3}
$$
The diagonal lift in (3) is summed at the bare
sites, with reference $r_\beta$ in Equations and
the matrices acting in the units specified below.
It is the field part of the ordinary single
insertion. The vectors $c_{\beta,N}$ are in the
fixed complements. The second term consists of the
actual equations (2), (4), (5) of Equations on
the profiles (2), including their prescribed
finite differences and all terms with deletions.
With
$$
        K_N=1+\sum_{\substack{\beta\\ b_\beta\ge w_0}}
                         |c_{\beta,N}|
$$
the coefficients of the rows in $R_N$ on
$g_\beta$, in their own units, cost at most
$C_\epsilon K_N M^{b_\beta-4+\epsilon}$.
In the joint test units this costs at most
$C_\epsilon K_N M^{b-4+\epsilon}$. The arrays
of $G_N$ alone including its extracted scalars
satisfy
$$
   \|G_s\|+|W_s|
       \le C_{\epsilon,A}K_N
                  M_{0,s}^{b-4+\epsilon}M_{s,N}^{-1/20}.           \tag{4}
$$
All statements hold at sufficiently large selected
$d$ and $N\ge N_0(d)$. The maps of the input are
linear with a common choice for all tests $\Phi$.
$K_N$ grows at most polynomially. Its boundedness
will require separate information from the
expectations.

## 2. Projection at the cutoff

Use the joint readings $\mathcal P$ of Columns
at top $b$. Write $\mathcal T_s$ for the linear
sum over the children. Suppose first $b\ge w_0$.
Start at $N$ after separating any initial
scalar. Take
$$
 \begin{aligned}
 z_N&=(\mathcal P\mathcal D_N)^{-1}\mathcal P U_N,\qquad
 Q_N=U_N-\mathcal D_N[z_N],\\
 z_s&=(\mathcal P\mathcal D_s)^{-1}\mathcal P\mathcal T_s Q_{s+1},
       \qquad Q_s=\mathcal T_s Q_{s+1}-\mathcal D_s[z_s]
                  \quad(r\le s<N).
 \end{aligned}                                                     \tag{5}
$$
Here $r$ is a fixed eligible level for the joint
space, and $U_N$ on this line omits the separated
number. The coefficients $z_s$ are common in
the lifted frames of the roots at level $s$ by
Products §2. Every $Q_s$ has zero readings.
In the joint units $\rho_s=b_s^2a_s$ use Columns
(6)–(7) to put
$$
             \mathsf w=z_N+
                \sum_{\substack{r\le i<N\\\mathrm{levels}}}
                              \mathcal L_{N,i}z_i.                  \tag{6}
$$
Indeed the field coefficient of the propagated
array of $U_N$ at $s$ is the sum of
$\mathcal L_{i,s}^{-1} z_i$ over $i\ge s$.
By (6) the array of $U_N-\mathcal D_N[\mathsf w]$
at $s$ is exactly
$$
           Q_s-\mathcal D_s\Big[
              \sum_{\substack{r\le i<s\\\mathrm{levels}}}
                           \mathcal L_{s,i}z_i\Big] .               \tag{7}
$$
These formulas concern the remaining arrays,
with all extracted scalars recorded separately.

Write $B_N$ for the input cost in (1). At fixed
lists, for every small $\eta>0$, Columns (3)
with the child count and the zero readings gives
$$
   \|Q_s\|+|z_s|
          \le C_\eta B_N M^\eta M_{s,N}^{3-b+\eta}.
$$
Indeed the step factor is $C_j L^{3-b}$ with
$j=J_{s+1}$ and $L=L_{s+1}$. The product of all
pre-ratio constants can use exponent $\eta$
by Breaking (1), after a fixed initial range.
The input projection and any final reserve
can use the factor $M^\eta$ by Step (3)–(4).
With Columns (8), at loss $\eta$, the terms
in (6) therefore sum with ratio bounded by
$3^{-1+2\eta}$. For (7) the same summation
uses
$$
 M_{i,s}^{b-4+\eta}M_{i,N}^{3-b+\eta}
           =M_{s,N}^{3-b+\eta}M_{i,s}^{-1+2\eta}.
$$
Thus $|\mathsf w|\le C_\epsilon M^{b-4+\epsilon}$
and (7) is bounded by the right side of (4)
with $K_N=1$, taking smaller losses first.
For example before weakening the rate its
bound is $C_\eta M^{b-4+3\eta}M_{s,N}^{3-b+\eta}$
using (1) with $\eta$ and allowing an endpoint
factor. This is
$C_\eta M_{0,s}^{b-4+3\eta}M_{s,N}^{-1+4\eta}$.
If $b<w_0$, take no vector and use
$C_jL^{4-w_0}$ directly. Then $b-w_0\le-1$
in the given parity. This proves the same
bound in that case. Any steps below the fixed
reference cost fixed factors.

## 3. Removing the null directions at their raw size

Change the end units from $\rho_N$ to $a_N$
as in Equations §3 and keep physical coefficients
at the fixed reference. The powers of $b_N$
cost less than any positive power of $M$ with
a fixed prefactor. On the joint diagonal,
$\partial_{x_i}$ for $i\ne0$ acts by $\partial_{u_i}$,
whereas
$$
          \partial_{x_0}=\partial_x-
               \sum_{\substack{i\in A\setminus\{0\}\\
                                  \mathrm{positions}}}
                     \partial_{u_i}.
$$
The ordinary multinomial formula, including
all its signs, preserves the total number
of derivatives. Thus the lift of $\mathsf w$
is the sum of one-profile lifts on $g_\beta$.
A derivative in $u$ has the factor $a_N$
before it acts on $\Phi$. Move all these
factors into the one-profile vectors
$\mathsf w_\beta$ at $N$. In the remaining
tangential derivatives use $a_N\partial_x$
at $N$. The result is
$$
                 |\mathsf w_\beta|
                   \le C_\epsilon M^{b_\beta-4+\epsilon},
      \qquad \mathsf w_\beta\in\mathcal V_{b_\beta}.                \tag{8}
$$
This identity uses that the bare $D_N^{(w)}$
is the fixed stencil of weight $w$ evaluated
at the root. There is no replacement of
test values in the original $U_N$ by test
values on a diagonal. Only the projected
term has been rewritten.

In the following single-profile calculation
use $r_\beta$ and $a_s$ units of Equations
(7)–(13), including on the reference coordinates.
Decompose exactly
$$
       a_{r_\beta}^{-4}
          \mathcal L_{N,r_\beta}^{-1}\mathsf w_\beta
                 =c_{\beta,N}+n_{\beta,N},
       \qquad n_{\beta,N}\in\mathcal N_{d,N}
                               \ \text{at top } b_\beta .
$$
The fixed complement remains transverse to
this space with bounded projection for all
large $d$ and $N\ge N_0(d)$. Otherwise one
can choose limit points first at the offending
periods and then in increasing periods,
contradicting Equations (15) by compactness
of the finite Grassmannian. Equivalently
take a positive angle smaller than half the
limiting angle and use a closed set of bad
subspaces. The vectors are at most polynomial
in $M$ by (8), Return (1) at $w_0$ for the
inverse and the fixed unit conversions at
the reference.

Let $\mathsf w_i$ be the effective columns of
the chosen equation basis at this top. Use
the exact identity
$$
 \begin{aligned}
 \sum_{\substack{i\\\mathrm{basis\ rows}}}\alpha_i\mathsf w_i
    &=a_{r_\beta}^{4}\mathcal L_{N,r_\beta} n_{\beta,N}\\
    &=\mathsf w_\beta-
                    a_{r_\beta}^{4}\mathcal L_{N,r_\beta}c_{\beta,N}.
 \end{aligned}                                                     \tag{9}
$$
Equations Lemma 3 and (10)–(12) bound the
inverse on this range by a constant. With
(8) and Equations (7),
$$
             |\alpha|\le
                C_\epsilon M^{b_\beta-4+\epsilon}
                                    (1+|c_{\beta,N}|).             \tag{10}
$$
At the two lowest tops omit (9) altogether.
For all other tops replace the lift of the
first line of (9) by
$$
  \sum_{\substack{i\\\mathrm{basis\ rows}}}
      \alpha_i\mathcal R_i
   -\sum_{\substack{i\\\mathrm{basis\ rows}}}
      \alpha_i\big(\mathcal R_i-\mathcal D_N[\mathsf w_i]\big)
$$
on the indicated test. This uses the actual
equations including the summation by parts
rows. The first sum gives $R_N$ in (3).
For the second sum, (10) times Equations (11)
gives in one-profile units a bound
$$
   C_\eta K_N M_{0,s}^{b_\beta-4+2\eta}
                                 M_{s,N}^{-1+2\eta}.
$$
For a joint test, restriction after $|\beta|$
derivatives costs at most
$C\rho_s^{-|\beta|}$ when the remaining
single test uses $a_s$ units. Indeed, every
further derivative along the diagonal gives
a sum of individual derivatives times
$a_s/\rho_s\le1$. For a fixed top the needed
number of such derivatives is fixed. Choose
enough derivatives per original address.
This changes the power at $s$ to $b-4+2\eta$,
as required. At $N$ the analogous conversion
proves the asserted joint raw size of $R_N$.
We never multiply the error for a unit vector
in a null space at physical reference by the
norm of $n_{\beta,N}$.

## 4. The linear remainder

Take in $G_N$ the difference in (7) before
propagation, and the negative of the second
sum following (10). In these identities we
retain every scalar when returning to the raw
insertions. In particular a constant extracted
at $N$ belongs to $G_N$ whenever its originating
difference does. The kets are always those
of the original theory.

For the scalar estimate in (4) use the ordinary
one-step linear scalar bound of Columns (2)
at $w_0$ on the **remaining array at $s+1$**.
The sum over children and the change of units
to those at $s$ cost $C_j$ times a fixed power
of $L$, with the usual additional cover reserve.
The extra factor $L^{1/20}$ for changing
$\omega_{s+1}$ to $\omega_s$ is also of this
kind. By Step (3)–(4) these costs fit into any
chosen positive loss at $s$ with a fixed
constant. Use the preceding bounds with
smaller losses. At $N$ the raw scalar bound
uses (1), (8), (10) and the same estimates
on the actual stencils of Equations Lemma
2(a), with $M_{N,N}=1$. This proves (4)
including all numerical entries. Throughout
this argument an extracted scalar passes
separately, never as an input to a later
linear contraction.

All single-profile contributions to (3)
are lifted from the same microscopic sites
with the joint tests in (2). Their simultaneous
chart change uses the product of the original
transition signs. The equalities of arrays in
the proof apply to their remaining parts.
All scalar subtractions, mixed counterterms
and differentiation of a further word have
still to be made when applying (3) inside
an expectation. In particular (4) does
not by itself give an estimate of $G_N$
against a colliding insertion.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
