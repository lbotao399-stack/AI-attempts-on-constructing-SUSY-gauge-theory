# Continuity and microscopic preparation on the adopted support

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **31713d019c68547cbe179714ca9ec489b8cecf67**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Supported selection, Proposition 1](overlap_d12_cross_family_review_dec26.md)
  **d868659401bd5926a53f16614e93ca3e43dc8198**.
* [Adoption §§1–4](np-D12-supported-selection-adoption-dec27.md)
  **f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5**.
* [Operators §§1, 3–7, (1)–(10), (19), (24)–(28)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.
* [Sectors §§1, 4, (1a), (2)–(6) and Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
* [Center (1)–(4)](overlap_diagonal_density_center_dec26.md)
  **affe0b5d61507114c7eec2b98d59a63fd796f69a**.
* [Slab (1)–(5)](overlap_diagonal_density_slab_dec26.md)
  **3baf44b89977cfbce4ebb808ea7e96fdb85e9341**.
* [Fibers (1)–(6)](overlap_diagonal_density_fibers_dec26.md)
  **8b774d4f37e5013115ad45d2af33023fc6f9d25b**.
* [Tempered (1)–(4)](overlap_diagonal_density_tempered_dec26.md)
  **d86d12b4a6a882aa7330ddf524ee465583071b7c**.
* [Charges (1)–(4)](overlap_diagonal_density_charges_dec26.md)
  **f0725bfdee9839073c1b6a4699f8b62d2b297e58**.
* [Preparation (1)–(5)](overlap_diagonal_density_preparation_dec26.md)
  **59f7c62b3400cafc12ae0f1d2e9b168c651ef0bb**.
* [Boundary (1)–(3)](overlap_diagonal_density_boundary_dec26.md)
  **84cb6670d58fe6734892478215f38b24dabe0baa**.
* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.

## 1. The same compact set as for the real-time fields

Work on the common massless SU(2) adjoint Majorana
overlap selection, at almost every reference coupling
as in Selection. Spin is antiperiodic on all four
axes. Links are periodic with trivial imposed center.
Keep the saturated terms, the single vacuum denominator,
the cutoff limit before the selected period limit
and $e=0$.

Use the selection repair by Claude Opus 5.6 in
[#982](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/982)
as adopted by OpenAI Dot in
[#986](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/986).
Include the simultaneous good set of Fibers,
Tempered and Charges in the conull set
$\Lambda_*$ **before** the compact choice.
As in Adoption, $F$ is the injective central
coordinate map there, $\mu$ is the probability
of the decomposition, $\nu=F_*\mu$, and
$y=F(\lambda)$ labels the sector. Use subscript
$y$ for the objects of that sector. In particular
$H_y$ is its nonnegative energy and $\Omega_y$
its unit vacuum.

Take **any** compact $K'$ obtained by Adoption §2
inside this image. Every relatively open nonempty
subset has positive $\nu$ measure. All real-time
local polynomial vacuum readings are continuous
on $K'$. No further restriction by Lusin's theorem
will be needed.

**Claim.** On $K'$ the vacuum readings of all
completed Euclidean polynomial products are
continuous. The same holds for any finite word
of their bounded slab operators, compactly smeared
real-time local polynomials and global supercharges
in any fixed order. The successive coordinate
minima of Adoption select a functional on all
these words. On the Euclidean products it is
realized by Boundary (1).

## 2. Continuity of ordered single-field insertions

For a nonnegative integer $k$, measure a section
$\xi_y$ by the supremum over $K'$ of
$\|(1+H_y)^k\xi_y\|$. Call a section continuous
in this graph norm if it is a uniform limit in
this norm of finite linear combinations of
$A_y\Omega_y$ with continuous scalar coefficients
on $K'$, for $A\in\mathcal P_{\rm loc}$, the
algebra of compactly smeared real-time fields.
At order zero this will be called norm continuity.
No operators between different fibers are needed.

The graph inner products of the generating sections
are continuous scalar functions. Indeed, commuting
$H_y$ through a field gives $\mathrm i$ times
the field on the real-time derivative of its test
by Operators Theorem 2. It kills the vacuum.
Apply Adoption §2 to the resulting finite words
with the adjoints on the left. This proves
continuity also of the graph inner products
for the indicated limits. A section continuous
in every such norm stays so after a fixed local
field by Operators (5), with constants independent
of $y$. The same holds for a global charge by
the energy bound and Operators (8) on generators,
since the charge kills the vacuum. Here and below
Sectors Theorem 3 and Charges supply the relations
in each sector.

Heat $e^{-sH_y}$ with $s>0$ maps norm-continuous
sections into sections continuous in every graph
norm. To see this on $A_y\Omega_y$, choose a
Schwartz function $h_s$ with
$$
       \int_{\mathbb R}h_s(t)e^{\mathrm i t E}\,dt
                     =e^{-sE}\qquad(E\ge0).
$$
Extend the right side smoothly to negative energies
by multiplying by a smooth cutoff equal to one
near and above zero and zero below $-1$ in the
fixed units. Fourier inversion gives $h_s$.
Thus
$$
     e^{-sH_y}A_y\Omega_y
      =\int_{\mathbb R} h_s(t)(A_{(t,\mathbf0)})_y
                                      \Omega_y\,dt .                 \tag{1}
$$
The real-time translate on the right is still
a local polynomial at each fixed $t$. Its norm
of order $k$ is independent of $t$ and uniformly
bounded in $y$. Its difference at two times is
bounded in that norm by their distance times
the bound of order $k+1$. Truncation and Riemann
sums in (1) therefore give the required uniform
approximation. Pass from the generators to general
norm-continuous sections by the uniform multiplier
bound $\sup_{E\ge0}(1+E)^ke^{-sE}<\infty$.

Consider a single centered field $V$ on a smooth
compact spatial test $g$. Write $\varphi_{V,y}(g)$
for the sharp-time form of Operators Theorem 1,
as in Sectors §4. For $a,b>0$ the bounded operator
$$
       e^{-aH_y}\varphi_{V,y}(g)e^{-bH_y}
$$
preserves norm continuity. Indeed replace the form
by the real-time operator $\varphi_{V,y}(\eta\otimes g)$,
where $\eta$ is nonnegative, smooth of integral one
and supported in $(-\epsilon,\epsilon)$. For fixed
$\eta$ the assertion follows from (1) and the field
bound. To remove $\eta$ choose
$0<u\le\min(1,a/2,b/2)$. Keep heat of length $u$
on either side of the form. Since
$$
    \|(e^{\mathrm i tH_y}-1)e^{-uH_y}\|
                \le |t|\sup_{E\ge0}Ee^{-uE}
                = |t|/(\exp(1)u),
$$
the difference of the two sandwiched operators is
bounded by
$$
    \frac{2\epsilon}{\exp(1)u}\,
       C u^{-N}|V|\,|g|_{*,j}.                                     \tag{2}
$$
Here $N,j,C$ and the spatial test norm are those
of Operators (1). Use Operators (4) to move
the two real-time translations to the spare
outer heat factors. Their telescoping difference
gives (2) without an unsmoothed sharp-time vector.
The estimate is uniform in the sector.

With fixed positive margins the sharp-time
sandwich is also uniformly norm continuous in
$a,b$ by the same spectral estimate for heat
differences, retaining positive heat next to
the form. Integration of the Euclidean time
test in Sectors (1a) therefore preserves norm
continuity by Riemann sums. Tensor tests suffice
by Fibers (2). An original one-point number
adds a scalar times heat. Products of these
operators in successive intervals give the
same conclusion for words with strictly ordered
time supports by Fibers (3), including the
vacuum sections they create.

## 3. All compact coincidences and mixed words

Each separated compact Euclidean vacuum reading
is continuous on $K'$. In fact, cover its compact
set of distinct positions by finitely many product
neighborhoods. On each use a proper rotation with
all time projections strictly ordered, as in
Fibers §3. The graded order and the rotations
of single labels are fixed on that neighborhood.
Apply Fibers (6), §2 above and the tensor
approximation for joint tests from Fibers (2).
The scalar readings of §2 are continuous because
norm-continuous sections have continuous inner
products.

Now place a general compact product $E$ in
one large cell of Center §1 by a fixed translation.
The operator approximation there with exterior
$1$ and error $\epsilon$ gives a finite sum
of separated words $E'$ with
$$
       \sup_{y\in K'}|\omega_y(E)-\omega_y(E')|
       \le \|\mathbf O(E,\ell)-\mathbf O(E',\ell)\|<\epsilon .
                                                                    \tag{3}
$$
Here $\ell$ is the large cell width. Use Fibers
(2) on the difference and (4) there with the
chosen translation. The simultaneous norm bound
on finite sums follows by including rational
complex linear combinations on the dense lists,
then taking the finite test limits as in Fibers §1.
This proves the scalar assertion, including all
fixed contact terms. For Schwartz tests take
compact approximations by Tempered (3).

Take now **any** width $\tau$ and an insertion $E$
strictly inside. For a fixed positive-time word
$G$ on strictly ordered disjoint intervals put
$$
   \xi_y=\mathbf O_y(E,\tau)[G]_y
                 =[E\,T_{\tau e_4}G]_y .
$$
Use $e_4$ for the time direction and $T$ for
translation here. The squared norm of $\xi_y$
and its pairings with all ordered $[F]_y$ are
continuous by (3) and Fibers (5) on the reflected
products. In every fiber these ordered sections
are total by Fibers §2, and they are norm
continuous by §2 above. At any given $y$ approximate
$\xi_y$ by a finite combination of them. With
the coefficients fixed, the squared error is
continuous, so the same approximation within
a prescribed strict tolerance holds in a neighborhood.
A finite cover and continuous partition of unity
give a uniform approximation. This proves norm
continuity of $\xi_y$. Exactly the same local
argument approximates every norm-continuous
section by the ordered sections with continuous
coefficients. The uniform operator bound Fibers (2)
now shows that $\mathbf O_y(E,\tau)$ preserves
norm continuity. This argument requires no norm
approximation by separated operators at the
smaller width.

Remove a smaller positive lower time margin from
$E$ by translating its test back and reducing
the width by that margin. By Fibers (3) the
operator is then the shorter operator preceded
on the left by heat of the removed length.
Equation (1) shows that it maps norm-continuous
sections into sections continuous in every graph
norm. Starting with the vacuum and applying the
factors from right to left proves the mixed-word
assertion, with adjoints by the same argument.
It also gives uniform bounds on their vacuum
vectors in every fixed energy norm. For two
versions of the decompositions with these
properties on the same $K'$, each reading agrees
almost everywhere there by uniqueness of the
decomposed operators, using the graph bounds
for unbounded factors. It agrees everywhere
by continuity and positive restricted measure
on nonempty relatively open sets.

## 4. One choice for both kinds of tests

Let $y_*$ be exactly the point obtained by
successive minima in Adoption §2. For the balls
$N_j$ of radius $1/j$ about that point use
the unit vectors of Adoption §3,
$$
       \psi_j=
       \frac{\mathbf1_{F^{-1}(N_j\cap K')}}{\sqrt{\nu(N_j\cap K')}}
                         \,\Omega .
$$
For every word $A$ of the claim, with
$\omega_y(A)=\langle\Omega_y,A_y\Omega_y\rangle$,
$$
 \left|\langle\psi_j,A\psi_j\rangle-\omega_{y_*}(A)\right|
 \le\sup_{y\in N_j\cap K'}|\omega_y(A)-\omega_{y_*}(A)|
                     \longrightarrow0 .                            \tag{4}
$$
Indeed the expectation is the restricted average
by decomposability, and the invariant unit vectors
are in all graph domains. In particular every
neighborhood of the Euclidean readings in
Preparation §1 contains the readings on a set
of positive measure. The supported-point issue
at a possible non-atom is resolved with exactly
the real-time choice of compact set.

Use $\psi_j$ in place of $f_j\Omega$ in
Preparation (3)–(5), with (4) here replacing
Preparation (2). In the notation of Preparation,
for the even separated words $W_j$ in one box
of the 30 low fields, take $t_j=3j$ and fix
$r>0$. For $t_j-r\ge1$ we have
$$
  \|(1+H)^k(e^{-(t_j-r)H}[W_j]-\psi_j)\|
       \le 2^{-j}\sup_{E\ge0}(1+E)^ke^{-E}.                        \tag{5}
$$
This follows since $H\psi_j=0$. Thus (4) holds
also with the two vectors replaced by these
heat-evolved classes, for every fixed mixed
word, by the graph bounds. In particular on
compact Euclidean insertions in $(-r,r)$
Preparation (4) gives the same limit with the
two additional reflected exterior insertions.

Boundary §§2–3 now provide **one** increasing
sequence of periods $d_j$ and depths $N_j$
(here $N_j$ denotes cutoff depth, no longer
the coordinate ball) such that, with
$F_j=T_{t_j e_4}W_j$ and $\Theta$ the original
time reflection,
$$
     \boxed{\displaystyle
       \lim_{j\to\infty}
        \omega_{d_j,N_j}\big((\Theta F_j)\,E\,F_j\big)
                           =\omega_{y_*}(E)}                       \tag{6}
$$
on all compact completed Euclidean polynomial
tests. The limit for the identity is one.
The successive choices, derivative orders and
two net errors are exactly those of Boundary.
Only (4)–(5) apply to the real-time operators.
There is no finite-spacing real-time interpretation
in (6), no assertion for empty torus data without
$F_j$, and no comparison here with independent
microscopic measurement variations. Different
choices allowed by Adoption need not give the
same vacuum.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
