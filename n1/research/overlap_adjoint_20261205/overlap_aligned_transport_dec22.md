# A one-density estimate for rotations on the physical terminal tree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c0001bf75afa5c59438854d0cd6b30c7f4a97ce7**.

Use [the physical density (1)–(10)](overlap_aligned_density_dec22.md)
at **5ea58ca2e54445de0e05dd7fbf87551404759f98** and
[the angular norm (1)–(6)](overlap_sparse_angles_dec22.md)
at **c82ead509f259b1336ef3e462b95357598d1cb58**.
Here $M$ always denotes the inverse of the shifted physical
matrix. Call the Taylor order $m_*$ in this proof. Keep the
antiperiodic time seam, the complete $Q$, contacts, single
Majorana exponent, positive smooth gauge product and fixed
terminal grid of the physical density.

## 1. One group of terminal subcells

For each selected run $w_i$ of length $L$ choose one cube
$C_i$ of $L^4$ fine sites in its terminal cell whose paths
use the complete run. Take the cubes disjoint, with the
path restrictions of physical density §2. Let $E_C$ be
the diagonal indicator of their union. Take a nonempty
group and put $\Theta_C=\|E_C J\|_{\rm HS}^2$. Use $J$ and the
shifted inverse test (1) of physical density and the
run test (5) just on this group. For every $\epsilon>0$
and $B>0$, uniformly for every such group at large $N$,
$$
 \boxed{\displaystyle
 \mathbb P_{\rm top}\!\left\{
   \text{both tests},\
   \|Q E_C J\|_{\rm HS}^2>N^\epsilon (L/b)^4\Theta_C
                         \right\}\le C_{\epsilon,B} N^{-B}.}         \tag{1}
$$
This is a **joint event**. There is no assumed lower bound
on the mass of the test set. There is also no division by
a hard-sector integral. The proof will charge all integrals
to $Z_T$ itself.

Fix one terminal coordinate row of this group. Its color
is a real unit basis vector. For each relevant run choose
the axis of (6) of physical density perpendicular to that
color transported down through the strict prefix to the run.
The prefix uses only unselected links. Thus each complete
run, in that row, has only the two frequencies $2,-2$
under (6). The adjoint rotation has angle twice the
fundamental one, and its constant projection on the axis
is zero in this contraction. Irrelevant runs can be
omitted. Use the full density, including other rows and
all partial traversals, when making these changes.

At one of the finitely many windows write $p=p_{\rm hard}$
and $F$ as in physical density (3). Take $A_0$ fixed so that
$F\ge N^{-A_0}$ on the test, and write
$$
             b_i=\partial_i\log(wp),\qquad
             \Lambda=N^{-a},\qquad a=(\lambda-\nu)/2>0.
$$
These $b_i$ are log derivatives at a run, distinct from the
physical width $b$. Choose a fixed $u>0$ with $8u<a$.
Use fixed nested relaxations of the spectral, trace and run
tests throughout. Constants for the bounds are uniform
in the rank and window in this finite list.

## 2. At most a fixed number of large derivatives

With exception of top probability smaller than every inverse
power on the tests, fewer than $m_1$ coordinates have
$|b_i|>N^{-3u}$, for a fixed $m_1$. Here is the argument,
including the dependence of the density on the rotated rows.

Choose an order $k_1$ such that $C N^{2c}(\Lambda N^{4u})^{k_1+1}
=o(N^{-A_0})$, with $c$ as in sparse angles (1)–(2).
Take $m_1>d+k_1$ with $d$ bounding frequency supports there.
On any prescribed list of $m_1$ large derivatives change the
angles by $N^{4u}$ each, with prescribed signs agreeing with
the derivatives. At every subset of these changes the real
Taylor remainder in the slow coefficients of (3) of physical
density, keeping the phases exact, is $o(N^{-A_0})$ by
(10) there. The fields stay in the enlarged window since
$\Lambda N^{4u}=o(1)$, by the displacement proof of §2
there with $2u$ in place of $u$.

The alternating sum over all subsets vanishes on the truncated
expression. Indeed each phase times monomial involves at most
$d+k_1$ coordinates, so a position missing from it cancels
the two terms differing there. Since the original value is at
least $N^{-A_0}$, some **nonempty** subset gives
$F(g_y U)\ge 2^{-m_1}N^{-A_0}$ for large $N$, using
nonnegativity and the triangle inequality. For each such subset
the initial linear increase of $\log(wp)$ is at least $N^u$.
The second order cost is at most $C_{m_1}\Lambda^2 N^{8u}=o(1)$
by (7) of physical density along the segment. Therefore
$$
                 (wT_b)(U)\le N^C e^{-N^u/2}
                                          (wT_b)(g_y U).            \tag{2}
$$
Here we used $T_b=c_b^{r/2}p F^{1/4}$ and the fixed polynomial
upper bound on $F$. For each list, sign choice and subset the
map is a fixed Haar-preserving translation. Integrate (2) on
the fields satisfying it and sum. The number of choices is
polynomial since $m_1$ is fixed. This proves the assertion
without a priori control of a first log derivative.

## 3. Normalization on a common support

Enumerate each possible exceptional list of fewer than $m_1$
runs, including the empty list. Temporarily discard those
run coordinates from the action and their cubes from the
observed row. The density still contains them. On the part
of the test covered by this list all remaining $|b_i|\le
N^{-3u}$. For each list there is a common smooth weight
$0\le\chi\le1$ equal to one on this part of the test,
supported on a relaxation $E$, with
$$
 \begin{aligned}
     \int_E wp\,dU &\le N^{C_3} Z_T ,\\
   \left|\partial_i^j(\chi wp)\right|
                  &\le C_j N^{-uj} \mathbf1_E wp
                      \qquad(0\le j\le J_0).                        \tag{3}
 \end{aligned}
$$
The finite order $J_0$ can be prescribed after $C_3$,
and the weight can depend on that order. Only coordinates
still in the action occur in these derivative inequalities.
Use these assertions on the open support with zero extension.

First include the smooth tests of physical density §4.
Use also a cutoff equal to one when all remaining
$|b_i|\le N^{-3u}$ and supported where all are at most
$2N^{-3u}$. Apply its smooth maximum construction to both
signs of $N^{3u}b_i$ over these coordinates. On the support
of the other tests the derivatives of order $j\ge1$
of these arguments cost $C_j N^{3u}\Lambda^{j+1}$
by physical density (7). The resulting cutoff has derivatives
bounded by $C_j N^{-uj}$ after absorbing logarithms.
The log derivative of $wp$ itself on the support of the
product is bounded by $2N^{-3u}$ in each remaining coordinate,
and the higher ones by $C_j\Lambda^j$.

Finally apply sparse angles §§2–4 to $F$ with the remaining
coordinates. Multiply by a smooth cutoff on its squared norm
$B(U)$ of that lemma, one above $2 N^{-B_0}$, zero below
$N^{-B_0}$, where (4) there uses $A_0$. Use (5) there at
accuracy $J>B_0+uJ_0+1$, increasing $m_*$ accordingly.
Together with the other cutoffs this proves the derivative
part of (3). Take $E$ to include the corresponding closed
transition regions in the open gauge support, with the stated
bounds including $B(U)\ge N^{-B_0}$. In particular it may
contain actual top zeros. If no coordinate remains, take
$B=F^2$ and no derivative tests in (3).

For the first line of (3), apply sparse angles (6) at
each point of $E$. Each shift in it has at most $m_0$
angles, all at most $N^{2u}$ in magnitude. By the **initial**
first derivative bound and (7) of physical density,
$$
       |\log[(wp)(g_y U)/(wp)(U)]|
           \le C_{m_0}(N^{-u}+\Lambda^2 N^{4u})\le1
$$
eventually. The shifted field stays in the larger window
with the same rank, and $F(g_y U)^2\le N^C F(g_y U)^{1/4}$
there. After multiplying (6) of sparse angles by $wp$,
integrate over $E$. At each fixed real shift, Haar preservation
bounds the resulting integral by $C N^C Z_T$. Sum the
polynomial number of subsets and use that each truncated
shift probability has mass at most one. This proves (3).
The exponents in sparse angles (4) and (6), the number $m_0$
and the exponent in the upper bound on $F$ are independent
of $J_0$ and the final Taylor order. This independence is
needed below.

All cutoffs can be used in integration by parts on the original
product group. For fixed $N$ the separating circle stays away
from the spectrum on their support. The active links have a
positive lower margin on each incident face by (4)–(5) of
physical density. At other boundary faces only the original
smooth zero-extension of the weight is needed for these
derivatives. Equivalently integrate along the circles (6),
where the other faces are constant.

## 4. The high moments

Use the row chosen in §1 with only the remaining cubes. Write
its unsmoothed pieces as $R_i$ on cube $C_i$, with zeros
elsewhere. Thus $\|R_i\|\le(L/b)^2$. Along the action,
$R_i$ is the sum of two angular characters of weights
$\pm2$ in $y_i$ alone, with row coefficients $R_i^\pm$
of the same support and norm at most $(L/b)^2$. More
precisely these coefficients at a field are its two Fourier
projections, hence transform by the indicated characters.
The product $R_i J$ need not be a character. Put
$$
             X=\Theta_C^{-1}\left\|\sum_{i\ {\rm remaining\ runs}}R_i J
                                      \right\|^2 .
$$
Here $\Theta_C$ still includes the discarded cubes. Its
reciprocal is at most $2\mu^{-2}$ since $\|D\|\le1$.
Moreover $|\partial_i^j\Theta_C|\le C_j\Lambda^j\Theta_C$.
Indeed write it as $\|E_C(G-\mathrm i)^{-1}\|_{\rm HS}^2$.
Each derivative of the inverse in this norm keeps the initial
$E_C(G-\mathrm i)^{-1}$, followed by factors of the form
$(\partial_i^h G)(G-\mathrm i)^{-1}$ of norm at most
$C_h\Lambda^h$ by (9) of physical density on the adjoint
side and angular contraction. Use the same estimate for the
conjugate norm factor. Thus derivatives of $\Theta_C^{-l}$ of
order $j$ cost $C_{j,l}\Lambda^j\Theta_C^{-l}$.

For each positive integer $l$ and every fixed $B'>0$ choose
$J_0$ sufficiently large in (3). We claim
$$
 \frac1{Z_T}\int X^l\chi wp\,dU
             \le C_l N^{C_3}(L/b)^{4l}+C_{l,B'}N^{-B'}.            \tag{4}
$$
Expand in $2l$ labeled run positions with their two frequency
choices, using $J^2$ between each pair of rows. If a net
frequency is nonzero, choose one such coordinate. The product
of the selected row entries carries an integer frequency
of magnitude at least two. Transfer $J_0$ derivatives to
the other factors, dividing by the frequency to that power.
This is Haar integration by parts in (6), using (3) and
the operator estimates (10) of physical density for $J^2$.
Each term in the product rule has all the row factors
unchanged and the $J^2$ factors differentiated as matrices.
With the original row norms it costs at most
$C_{l,J_0}N^{C_3+(4+2\gamma)l-uJ_0}$ in the divided integral, since
$\Lambda\le N^{-u}$. The number of assignments is at most
$(2n)^{2l}$. Choosing $J_0$ proves the error in (4).

In every term with zero net frequencies each appearing
run occurs at least twice. Write $E_i$ for the diagonal
projection on its cube and put
$$
 a_i=(L/b)^2\|E_iJ\|_{\rm HS},\qquad
            \sum_{i\ {\rm remaining\ runs}} a_i^2
                        \le (L/b)^4\Theta_C .
$$
For either phase $\|R_i^\pm J\|\le a_i$. Bound each
pair by the product of these costs. For each partition of
the positions into equal run labels, a group of size $h\ge2$
sums at cost at most $(\sum_i a_i^2)^{h/2}$ with the sum
over the remaining runs. Dropping distinctness between
different groups only increases the positive upper bound.
The power of the latter sum is $l$ altogether. This cancels the
denominator $\Theta_C^l$, and (3) gives the leading term of (4).

To finish, on the original tests multiply the estimates in
(4) by the polynomial upper price for $c_b^{r/2}F^{1/4}$.
The omitted cubes in this row have total norm after
multiplication by $J$ at most $m_1(L/b)^2\sqrt{\Theta_C}$ by restriction to their
support.
Use the triangle inequality and Markov on $X^l$. The fixed
factor from the number of terminal rows can be absorbed at
any positive $\epsilon$. The list count, number of windows
and cost of (3) are polynomial with exponents independent
of $l$. Choose $l$ first to beat them and $N^B$ at the
threshold $N^\epsilon(L/b)^4$, then $B'$ to cover also
$(b/L)^{4l}$, then $J_0$ and $m_*$. Add the exception of
§2 and sum over the fixed rows. This proves (1) with the
original complete top probability.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

