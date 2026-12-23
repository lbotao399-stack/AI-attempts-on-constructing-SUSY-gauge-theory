# Spatial observations on consecutive Wilson time slices

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14 and C18 at D01–D04 and D10. Li Botao,
operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the joint tail (1)–(6)](wilson_marked_paths_tail_dec23.md)
and [the lift as in the measured path law](wilson_marked_paths_law_dec23.md)
through **2c325b0cf752889fc3e16927db9f8f20be0c5f86**.
Keep the original signed cube, all masses of the search,
$\beta=4\log N$ and $Z_1$. Here $3\mid N$ is unnecessary.

## 1. Spatial averaging in an arbitrary history

On any $s\le N$ distinct time slices choose a list of at most
$r$ straight spatial edges per slice, $r$ fixed, with lengths
$L_e$ between $L$ and $N$, $L\ge C\beta$. On the same slice
require disjoint bonds within the list. Denote by $W_e$ the
ordered fundamental products. Use one **independent** spatial
translate of the whole list on each such slice. Sum that
translate $y$ over a cube of $B^3$ spatial sites, $1\le B\le N$,
with deterministic complex weights of modulus at most $B^{-3}$.
The weights, cubes and edge lists may vary by slice.

On each slice allow a scalar of modulus at most one and any
number of original ordered unit gluino rows in spatial counting
norm. At an observed slice their coefficients and the scalar
may depend arbitrarily on that translate and on the remaining
spatial links of the slice. At another slice they may depend
on all its spatial links. Use a total of $p$ rows, grouping
all coincident rows in their original order. The time ordering,
temporal Haar integrals and signs are unchanged. No relation
between placements on adjacent slices is imposed. Let $\nu$
be the resulting complex measure on the list of all $W_e$,
including the sums over translates and division by $Z_1$.

For doubled spin $k_e$ use the unitary irreducible matrix
$D_{k_e}$ of dimension $1+k_e$. For an integer $u\ge0$ put
$$
 \mathcal A_u(\nu)=
 \sum_{\substack{k\ne0\\{\rm label\ lists}}}
 \ \sum_{\substack{i,j\\{\rm matrix\ entries}}}
 \prod_{e\ {\rm edges}}(1+k_e)^{1+u}
 \left|\int\prod_{e\ {\rm edges}}
             \overline{D_{k_e}(W_e)_{i_e j_e}}\,d\nu\right|.
$$
Here $dW$ is product probability Haar. With positive constants
uniform in the indicated data put
$$
 \epsilon_B=
  \min\!\left(1,\sqrt{\frac{N^2\beta^{31/32}}{B^3}}
                              + e^{-cL/\beta}\right).
$$
Then $\nu$ has a continuous density and
$$
 \boxed{\displaystyle
 \left\|\frac{d\nu}{dW}-\int d\nu\right\|_\infty
 \le \mathcal A_u(\nu)
 \le C_J^p\left[(1+C_{u,r}\beta^{(4+u)r}\epsilon_B)^s-1\right].}    \tag{1}
$$
There is no factor per unobserved time. The estimate controls
an arbitrary bounded **joint** test of the edge products over
time in units of its supremum. Each $y$ has already been
summed in the measure. It does not bound the integral of the
absolute error conditional on each chosen translate.

To prove the low-frequency bound, fix all representation entries.
Call a slice active if some label there is nonzero. At each
active slice select one such edge of length $l$. Let $M$
be the summed multiplication in the enlarged space on this
slice, with $p_t$ rows. We claim
$$
      \|\rho_s^{1/(2N)} M\rho_s^{1/(2N)}\|_N
               \le C C_J^{p_t}\epsilon_B .                          \tag{2}
$$
Here $\rho_s$ is the single-slice density of the tail proof,
independent of the number $s$ of observations.
Subtract the selected entry left translated by a common $g$
on every term, and integrate $g$ against probability Haar.
The translated part vanishes by irreducibility. At fixed $g$
each difference divided by $2C_J^{p_t}$, after removing
the translate weight, has norm at most one and low-to-low
compression zero by the argument of the measured path law §2.
Only the selected edge must be disjoint from the other data
in its own term.

Partition the translates into classes with disjoint selected
segments in each class. Indeed a conflict requires equal
transverse coordinates and at most $2l-1$ possible axial
differences modulo $N$ including zero. Greedy coloring
uses at most $2l$ classes, also for winding segments.
For a class with $d$ members apply tail (6) with $L=l$
and multiply by $d/B^3$, using the weight times $B^3$
inside each normalized operator. Apart from $C C_J^{p_t}$
this costs at most
$$
 \frac{d}{B^3}\left[
   \sqrt{\frac{\beta (C N^2\beta^{-1/32}+2N\log N)}{l d}}
               + e^{-c l/\beta}+\frac1N\right].
$$
Here and below decrease $c$ when needed. The class sizes
sum to $B^3$ and the sum of their square roots is bounded
by $\sqrt{2l B^3}$. This proves (2), using also the trivial
bound by $C_J^{p_t}$. In particular the argument works
if the other rows or spatial multipliers at one time use
links directly next to an observed segment at another time.

At every other slice the same sandwiched operator has
$N$-norm at most $C_J^{p_t}$, by unitarity of the entries,
the coherent lift and the sum of absolute translate weights.
The trace of their product over **all $N$ times** is the
normalized coefficient, up to its original exterior sign,
since consecutive halves combine to one step. This identity
uses the independent sums over $y$. If $j$ times are active,
Schatten Hölder gives the coefficient bound
$C_J^p(C\epsilon_B)^j$. No time interval is counted twice,
even on consecutive active slices.

## 2. Summing the labels

For high labels fix a single time and a single translate.
Let $M$ now denote its multiplication, before averaging. For
the set of edges with $k_e\ge\beta$ we prove the single-slice
bound
$$
 \boxed{\displaystyle
 \| Z_1^{-1/N}G^\dagger M G\|_N
    \le C_J^{p_t}\exp\!\left(-c
                   \sum_{\substack{e\ {\rm edges}\\ k_e\ge\beta}}
                       L_e k_e\right).}                             \tag{3}
$$
We give the reduction of [thermal grid (5)](wilson_thermal_grid_dec20.md),
blob **8c45fdeec5f3b5dd1b1257ddb971fe15993f78a5**,
to one time. In the kinetic representation $G=W K^{1/2}P_{\rm G}$
the only integration variable to be changed is the middle
spatial configuration $U$ of this product. Each of the two
exterior kinetic variables is held fixed. Thus no operator
at another time needs to be continued.

Orient each high edge positively by taking the corresponding
unitary dual entries if necessary. Expand its product in
single-bond entries and resolve each left vector by the coherent
identity of [static forest §3](wilson_static_forest_dec20.md),
blob **ef3caebca8ce644d4a52e2feec0eb4059a22662e**.
On a selected fine bond $j$ in edge $e$ this and the intermediate
state sum cost at most $(1+k_e)^2$. With the resulting
constant anti-Hermitian generator $X_j$ perform the left
change $U_j\mapsto\exp(z v_j X_j) U_j$ with
$v_j=\kappa\log(1+k_e/\beta)$. Use the dual generator for a
conjugate entry. No selected bond is used on another edge of
the list. At $z=\mathrm i$ the selected coherent entry
therefore gains $e^{-k_e v_j}$ relative to its unit bound.
Neither the other entries nor the scalar and row coefficients
change. They may be merely measurable in the remaining links.

For clarity let $\mathcal C_z$ be this pullback on the middle
variables and put
$$
          A_z=W\mathcal C_z K^{1/2}P_{\rm G}
$$
with $W$ at **real** links. In a matrix element of the
continued integral the kinetic factors are
$A_{\bar z}^\dagger$ on the left and $A_z$ on the right.
The middle multiplication contains the changed entries
and the ratio of the continued scalar weight $v(U)w(U,Y)$
to its real value. The matrix of the joint rows is at
$Y$ throughout. This identity follows by Haar invariance
for real $z$, then by the analytic half-kernel convergence
of [electric (7)–(8)](wilson_static_electric_dec20.md),
blob **e080d072a2c3aa079791cfacca64f0b786e923e4**.
For fixed cutoff the scalar weights and representation
entries are holomorphic and bounded on compact parameter
sets, and the unselected Borel data are fixed under the
change. In the ratio use $v(U)$ for the magnetic weight,
distinct from the scalar shifts $v_j$.

By $W^\dagger W=B$ the two $2N$-norms of $A_{\pm\mathrm i}$
are exactly those of $B^{1/2}\mathcal C_{\pm\mathrm i}
K^{1/2}P_{\rm G}$. Apply electric (7) in the neutral sector.
The scalar ratio costs $\exp(C\beta\sum_j v_j^2 e^{4v_j})$
with the sum over selected bonds by the second derivative
argument in thermal grid §2, assigning each face to a bond
of largest shift on it. The real auxiliary density bounds
the middle rows by $C_J^{p_t}$. Hölder for the two halves
and that multiplication cancels $Z_1^{1/N}$. The log price
per selected bond, beyond the row bound, is at most
$$
    -k_e v_j +2\log(1+k_e)+C(1+\beta\epsilon_N^2)
                         +C\beta v_j^2 e^{C v_j},
$$
where $\epsilon_N\to0$ is from electric (7).
For $\kappa$ small the last term is at most $k_e v_j/4$,
since $\log(1+x)\sqrt{1+x}/x$ is bounded for $x\ge1$.
For $k_e\ge\beta$ and large $N$ the other positive terms
cost at most $k_e v_j/4$. Summation proves (3).
Averaging in the translate preserves it by the triangle
inequality. By polar decomposition the left norm equals
the sandwiched norm in (2). Use (3) on slices with a high
label, (2) on the other active slices, and Hölder over
the $N$ times as in §1.

Each edge contributes the multiplicity $(1+k_e)^{3+u}$.
Summing below $\beta$ costs at most $C_u\beta^{4+u}$ per
edge. A slice with at least one high label costs at most
$C_{u,r}\beta^{(4+u)r}e^{-cL\beta}$ by (3), which is bounded
by $C_{u,r}\beta^{(4+u)r}\epsilon_B$. A zero slice has no
label cost. Summing over the active subsets proves (1).
The Fourier series converges absolutely and uniformly,
and has the required measure by uniqueness on matrix
polynomials. The nonconstant terms give the first inequality.

## 3. Two ranges on the common cube

At $B=N$ and $L\ge c_0 N$ the right side of (1) divided by
$C_J^p$ tends to zero even for $\lfloor N^\alpha\rfloor$
consecutive observations with any fixed $0<\alpha<1/2$.
At the expanding physical sizes
$$
 b=3^{5j},\qquad a=(36b)^{-1},\qquad N=36\cdot3^{6j},
$$
take $B=b$ and $L\ge c_0 b$. Then $N^2/B^3=36^2\,3^{-3j}$,
so (1) after division by $C_J^p$ tends to zero for
$s\le N^\alpha$ with $\alpha<1/4$. The spatial average here
is over one fixed physical cube of side $1/36$. The observed
times may lie in a single shrinking physical time interval.
The mass may be chosen anywhere in the search for every
cutoff, including the open one-loop interval.

The conclusion replaces the observed edges by Haar against
the stated histories. It leaves the unobserved history
itself in the constant coefficient. No estimate of the
physical mass angle or nonzero separated interaction follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
