# Scientific review of the projection of a localized insertion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E11,
E12.2, E13.2, E14.2, E15.2 and E16.2. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI Codex
GPT-6 /root/folded_review, a distinct same-family internal AI
reviewer. I previously reviewed Flux, Pair, Rows and parts
of the microscopic contact argument.

**ACCEPT [Projection (1)–(10)](overlap_full_action_projection_dec26.md)**
at **477ac56aa43fbedf84ab6a8dc4b367103c7b766b** for one
admissible occurrence with the prescribed addresses and
test norms. Seven local inputs match main
**be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**.
[Return (1)](overlap_full_action_return_dec26.md)
**b6feb990635d49475411435d7399f062e56ea721** is present
after that base at **959321a50811025d7419603dfd64a78feef8eb06**.
All eight match the working files and branch commit
**8294d95bd62781ab4b23b7a2f5839e92ab3b50e2**.
I checked the two cited OpenAI Dot arguments at commits
**929e094582508dafb64cd87407cc6f66133b8c20** and
**e52652c58679386a3af10526480e5b6f0ceb40de**, respectively
blobs **1bd5e2ec44fcee0f50d60d6c0bfb3c8c9e0f73e1**
and **ebeeda131917775b741a65a833f7f022eb3bb0bd**.

I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The distinct sites
in (126.22) have a separation. I use the adjoint estimates
for coincident positions with one ordered transfer, all
ranks and the original vacuum. The setting is massless
adjoint Majorana overlap, periodic SU(2) links, all four
spin axes antiperiodic and trivial center background.

## 1. The joint projection

[Invariant fields (16)](overlap_fields_all_dimensions_dec25.md)
**62a24320746e84e9a011578754baed6f9886bbbd** and
[Columns §§1–4](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50**
give a unit triangular reading of the lift, with all
position derivatives. Translate every child and every
formal test in the lifted root frames. By
[Products §2](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**
this commutes with the projection and with taking the
child sum. The coefficients are common to all roots,
even though the individual child maps can differ.

For the mesh ratio $L=L_{s+1}$ the sum of the children
acts on a lifted vector by $L^4\mathcal M_s$.
Hence with $\mathcal L$ of Columns (7),
$$
 \mathcal L_{N,s}^{-1}\mathcal L_{N,i}=
 \begin{cases}
     \mathcal L_{s,i} & i<s,\\
     \mathcal L_{i,s}^{-1} & i\ge s .
 \end{cases}
$$
The array propagated from the initial nonscalar part
has $Q_s$ and the lifts of the second line applied to
$z_i$ for $i\ge s$, by induction in (5). Subtracting
the propagation of (6) cancels this entire range.
The lower range has a minus sign. It is empty at $s=r$.
At $s=N$ this gives $U_N-\mathcal D_N[\mathsf w]$
with its starting number still separate.

For nonempty readings the per-child gain on $Q_{s+1}$
is $L^{-b-1}$ in Columns (3), leaving $L^{3-b}$
after counting. [Breaking (1)](overlap_schedule_breaking_dec26.md)
**0992360b2935d173f30409d694a615f25f76e188**
bounds the product of the step constants by
$C_\eta M_{s,N}^{\eta}$ for each $\eta>0$.
The single endpoint costs use [Step (3)–(4)](overlap_schedule_step_dec26.md)
**6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
For $i<s$ the two exponents in the sum at $s$ add
on $M_{i,s}$ to $b-4+\eta+3-b+\eta=-1+2\eta$.
The tail thus costs at most $(3^{1-2\eta}-1)^{-1}$
times its prefactor, also in (6) with $s=N$.
Splitting the input and endpoint losses gives
$$
 M^{b-4+3\eta}M_{s,N}^{3-b+\eta}
       =M_{0,s}^{b-4+3\eta}M_{s,N}^{-1+4\eta}.
$$
For empty readings use $4-w_0$ in place of $3-b$,
where $w_0$ is $3$ or $7/2$. Then $b-w_0+4\eta\le -1+4\eta$ by parity. This covers negative tops.
Choose the losses smaller than required in (4)
before the fixed number of steps below the reference.

## 2. Diagonal derivatives and the equation basis

For an address multi-index $\alpha$ take $j_i$ of
the derivatives at position zero in each axis on
$-\,\partial_{u_i}$, leaving $\gamma$ on the common
coordinate $x$. The coefficient of
$\partial_x^\gamma g_\beta$ is
$$
 \frac{(-1)^{|\alpha_0|-|\gamma|}\alpha_0!}
      {\gamma!\prod_{i\ne0}j_i!},\qquad
 \gamma+\sum_{\substack{i\ne0\\\mathrm{positions}}}j_i=\alpha_0,
 \qquad \beta_i=\alpha_i+j_i .
$$
Here $g_\beta$ is (2), and factorials are taken by
axis. Thus $|\alpha|=|\gamma|+|\beta|$ and
$$
 \rho_N^{|\alpha|}=b_N^{2|\alpha|}a_N^{|\beta|}a_N^{|\gamma|}.
$$
The power of $b_N$ costs an arbitrarily small positive
power of $M$ with a fixed constant. The factor
$a_N^{|\beta|}$ gives (8), leaving $w+|\gamma|\le b_\beta$
for stencil weight $w$. The bare stencil for that
weight is common to all tops. This argument only
applies to the projected lift.

Use [Short §1 and Theorem 3](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**
and [Equations §§2–4](overlap_schedule_field_equations_dec26.md)
**674823e519b703f01a1f50f78ac91f3258a65b38**.
At either lowest top the null space is zero.
Otherwise take a closed set of subspaces making
angle with the fixed complement at most half
the limiting angle. If it recurred for unbounded
cutoffs at arbitrarily large selected periods,
compactness would give a cutoff limit point in
this set for each such period and then a period
limit point in it. This contradicts Equations (15).
Only the iterated onset $N\ge N_0(d)$ follows.

For the inverse preceding (9) use Return (1) before
taking limits. Its product estimate holds also at
$q=N$. Indeed the finite product of Columns (6)
with the volume factors has norm at most
$C_{b_\beta}^{N-r_\beta} M_{r_\beta,N}^{4-w_0}$
in the joint length units for a single position.
The constant to this power and the unit change at
$N$ cost $C_\eta M^\eta$ by the growing ratios
and Step. No interior restriction enters this
finite estimate. Thus the projection of (8) costs
at most $C_\epsilon M^{b_\beta-w_0+\epsilon}$
in reference coordinates, enough for polynomial
growth of $K_N$.

The uniformly conditioned columns are the chosen
independent raw equation vectors by Equations
Lemma 3 and (10)–(12). Evaluate the right side
of (9) before applying this inverse. With the
reference volume used once,
$$
 |\alpha|\le C\big(
    |\mathsf w_\beta|+
    a_{r_\beta}^4\|\mathcal L_{N,r_\beta}\|\,|c_{\beta,N}|\big).
$$
This $\alpha$ denotes the row coefficients of (9).
The inequality gives (10) from Equations (7), without
estimating the row error by $|n_{\beta,N}|$ or
inverting any redundant row. The sign of the difference
$\mathcal R_i-\mathcal D_N[\mathsf w_i]$ in $G_N$ is
negative. Equations (11) times (10) gives
$$
 K_N M^{b_\beta-4+2\eta}M_{s,N}^{3-b_\beta}
     =K_N M_{0,s}^{b_\beta-4+2\eta}M_{s,N}^{-1+2\eta}
$$
up to the fixed bound.

## 3. Single occurrence and scalars

For a unit joint profile, $l$ further diagonal derivatives
in $a_s$ units cost at most
$C\rho_s^{-|\beta|}(a_s/\rho_s)^l$ on the lifted hull.
The factor in parentheses is at most one. The first
factor is bounded by $C M_{0,s}^{|\beta|}$. Use the
fixed additional per-position derivatives before
taking any coefficient supremum. This recovers
the exponent in (4) and gives the joint cost of
the rows at $N$.

The original occurrence keeps its actual addresses,
including long supports. Every added lift or equation
is a separate summand using one occurrence. Centered
differences move all profile positions of the diagonal
together, by at most a fixed number of microscopic steps.
Their addresses stay within $C a_s$ of the assigned
ancestor at level $s$. The original transition signs
multiply under the simultaneous shift. Keep the
kernel chains, slot and link addresses, and the
startup payment of Equations Lemma 2(a) with its
corrected failed-test estimate. The common vectors
are independent of the tests. These facts give the
support and covariance needed in [Averaging §1](overlap_full_action_averaging_dec26.md)
**e10906b305aa1300233302096970da6d07cef745**.

At $s<N$ apply Columns (2) to the remaining array
at $s+1$. Including children, the change of the
target power and the rate in (4) costs at most
$C_j L^{4-w_0+b-4+\eta+1/20}$ before the additional
fixed reserves. Step absorbs such costs into a
further small loss at $s$. At $N$ the starting
number uses (1) and the actual row and lift costs,
with $M_{N,N}=1$. Only a newly extracted number
is charged at its level. A previously extracted
number never enters the next contraction. Extra
arbitrary diagonal scalar subtractions stay separate.

## 4. Checks and scope

I used **git rev-parse**, **git hash-object**, **git cat-file**,
**git show**, **git ls-tree**, **sed**, **rg** and
**python3 -I -B -W error**. The [Equations checker](check_overlap_schedule_field_equations_dec26.py)
**181a9a0ac0cf4287cc869d7ac43f43e6f510dd14** passed 2,670
comparisons. In 42 rational systems with two retained
and two residual coordinates I checked 225 level
identities including both endpoints, 183 child sums
and 183 scalar maps. A positive tail failed in all
183 noninitial ranges and reversed matrix order failed
in all 141 ranges with two or more factors. I checked
22 moving-null examples with bounded or growing
complement coefficients. Re-expanding the relative
derivatives at three positions on two axes recovered
all 924 original monomials through total order six.
I also checked 450 exponent choices. These are finite
tests of the algebra.

The decision is conditional on the cited estimates.
It supplies the raw decomposition and the input bound
with $K_N$ retained. Boundedness of $K_N$, the
expectation with colliding insertions and convergence
of its contacts require separate proofs. This review
does not change a grade or establish a gap. It is
internal AI review without external human review
or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
