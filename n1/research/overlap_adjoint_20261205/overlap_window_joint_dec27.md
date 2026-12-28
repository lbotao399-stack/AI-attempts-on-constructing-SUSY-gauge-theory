# Sharp joint height tests for charged pairs and retained gluinos

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **7bbd864741e7dbca745d340db1627e0cbf5883cf**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Births (1)–(5)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.
* [Mixed (1)–(7) and §§4–5](overlap_window_mixed_dec27.md)
  **d81a56bc8b44ddb2208da0238cea0840ec133e47**.
* [Kernel rule (1)](overlap_spectrum_exterior_dec25.md)
  **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**.
* [Output density §§1–3](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Single pair (1)–(2)](overlap_spectrum_rows_dec25.md)
  **57833aec8ec8d3a8493595afdc023e2ffb623b5b**.
* [Paired positivity (1)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.

## 1. Statement

Keep the hypotheses and notation of Births. Take a fixed
observation level $s$, arbitrary bounded Borel coefficients on
the retained gauge and instruction history $A$ from $s$ to zero,
and any two retained gluino rows at levels at most $s$. Use the
centered open ket and the charged mark of Births (4) at level
$t=t(N)$ with $\liminf t/N>0$. Use positions $a_t o$ of the mark.
Allow a scalar position profile, even meeting the observed cell.
In particular $t=N$ is allowed.

On an invertible field resolve both crossing lines by the heights
$c,d'$ of the **original fine** half overlap, in order of the
retained slots. Keep the two terms of the crossing determinant
with that order. Use the following extra joint weights on the
height pair, multiplying the ordinary two independent tests.
For each cutoff and draw let
$$
      \Psi(c,d')=\langle v_{d'},u_c\rangle,\qquad
      \sup_c\|u_c\|\le 1,\qquad \sup_{d'}\|v_{d'}\|\le 1 ,           \tag{1}
$$
with inner product linear in the second entry. The vectors may
depend measurably on the draw. They are common to all positions
of this mark. Use any finite dimension at a given cutoff, with
no bound on its growth. On a singular field assign $(0,0)$ to
the two compulsory kernel pairs and use the prescribed value
$\Psi(0,0)$ of modulus at most one there.

**Theorem 2.** For any countable preassigned list of sequences
of insertion levels, weights (1) and deterministic positive
units $e_N$, one further selection gives the following limits
simultaneously.

* Take independent intervals in $c/e_N$ and $d'/e'_N$ with
  arbitrary fixed endpoints, allowing either convention, singletons,
  products of such tests in several units on one line, and uniform
  limits of step tests. The integrated ordered coefficients converge.
  One may include all periods and fixed levels. The position tests
  include continuous functions, fixed coordinate boxes with either
  boundary convention and products by bounded Borel functions of $A$.
  They include bounded functions measurable in $A$ and continuous
  in position.
* After the cutoff limit let either or both thresholds decrease to
  zero. All four combinations of sharp low and complementary
  windows converge independently of relative rates, including
  thresholds in $c/a_N$ and $d'/a_N$. Their sum is the uncut
  reading with the same $\Psi$. For $\Psi=1$ this is the original
  centered reading, with the limit of Births §2 for continuous
  position tests in fixed reference coordinates.
* One may keep $c=d'$ and $c\ne d'$ separately. In the former
  part there is a uniform total variation estimate over **all**
  choices of the common height, even for a nonconstant position
  profile. More generally keep equal cells of any preassigned
  moving spectral partition separately from unequal cells.
  The costs for the unequal parts are at most twice those below.

For example one can record equality of the two heights in the
shrinking contribution, without identifying it with the event
that the two rescaled heights have the same limit. Multiplicities
at a single height stay together.

## 2. The estimate on joint tests

On $p_0>0$ take $K=D^{-1}-1$, $E_c=\mathbf1_{\{c\}}(|D|)$,
$B=B_s$ and
$$
 Z_c=\sqrt{q_N}\,B E_c K C^{-1},
 \qquad
 \rho_{N,Y}=\mathbb E_0\,Y(A)\sum_{c>0}\|Z_c\|_2^2\,\delta_c .      \tag{2}
$$
Here $C$ in the matrix is the charge matrix, $\|\cdot\|_2$ is
Hilbert–Schmidt norm and $\mathbb E_0$ is integration with
$p_0\,d\mu/\mathcal Z$ on the original law. As in Mixed (2)–(5),
for $Y\ge0$
$$
       Z_c Z_{d'}^\dagger=0\quad(c\ne d'),
       \qquad \rho_{N,Y}((0,1])\le C_{s,d}\int Y\,d\lambda.         \tag{3}
$$
For clarity, the orthogonality follows before integration from
$KK^\dagger=|D|^{-2}-1$ and unitarity of $C$. It precedes
multiplication by the moving substitution $H_t$ of Births (1).

For ordered unit rows $f,g$ in the output coordinates use
$\alpha(c),\gamma(d')$ as the two scalar tests. Define two
arrays with a vector coordinate on their entries by
$$
 U=\sum_{c>0}\alpha(c)\,(fZ_c)\otimes u_c,\qquad
 V=\sum_{d'>0}\gamma(d')\,(gZ_{d'})\otimes\bar v_{d'}.              \tag{4}
$$
The bar is in one orthonormal basis. The pairing of the extra
coordinates is bilinear. Equation (3) gives
$\mathbb E_0 Y\|U\|^2\le\int|\alpha|^2d\rho_{N,Y}$, and likewise
for $V$. These estimates allow draw-dependent $f,g$ of norm at most
one. For nonconstant random filters, the corresponding pointwise
sum before expectation holds.

Multiply the fine index of each array by $H_t^T$ on the right,
calling the results $U',V'$. The norms increase by at most the
constant in Births (2) for the chosen sequence. Take a profile
$G(A,x)$ of modulus at most $Y(A)$. With only the mark sign
the filtered expression on invertible draws, in source order, is
$$
  -\tau \sum_{e}G(A,x_e)
   \left[(U'e^T)\cdot(V'(\bar eJ)^T)
         -(U'(\bar eJ)^T)\cdot(V'e^T)\right].                     \tag{5}
$$
The sum uses first coordinates and the dot denotes the bilinear
pairing above. Indeed each two-slot self-contraction of the mark
vanishes by chirality. The Pfaffian on the four slots has crossing
signs $-,+$, and the two factors $\sqrt{q_N}$ and the two copies
of $H_t$ give exactly Births (4). Reversal of row chirality by
$K$ forces both nonzero output rows to have chirality $-\tau$.
The formula uses the common assignment on both determinant terms.
A selection within one degenerate spectral space or an unrelated
weight on each Wick permutation is unnecessary.

For the integrated coefficient $\mathcal I_+$ of (5) we therefore have
$$
 \boxed{\displaystyle
 |\mathcal I_+|
 \ \le\ C_\epsilon
    \left(\int|\alpha|^2\,d\rho_{N,Y}\right)^{1/2}
    \left(\int|\gamma|^2\,d\rho_{N,Y}\right)^{1/2}.}                \tag{6}
$$
Here $t\ge\epsilon N$. First apply Cauchy–Schwarz over the
paired columns, then under $\mathbb E_0$ with $Y$ on both factors.
For $\Psi=\mathbf1_{c=d'}$ choose orthonormal vectors indexed by
the distinct heights. Multiplying $u_c$ by an arbitrary phase
depending on the height and draw preserves the bound. Thus even
the integral of the sum of the absolute **diagonal** coefficients
before gauge averaging satisfies (6). To see the assertion directly,
choose the phases to cancel the arguments in the sum of (5) at each
common height, taking one on zeros. The same proof takes the sum
of absolutes of the within-cell readings of any measurable
partition by using the cell vectors and one phase per cell.
The complement is the difference from $\Psi=1$.
These statements make no total variation claim over a completely
arbitrary partition of the plane of two heights.

On $p_0=0$ the index and paired multiplicities require at least four
complex kernel coordinates. The kernel rule thus leaves exactly
the top with all four filled, with two coordinates on each side
or all four on one side. Mixed output chiralities would give odd
multiplicities and vanish. With equal output chiralities use
polarization in the output line as in Mixed §2 and trace over the
fixed basis. For each such line, Births (5) on the singular event
and Mixed (3) give a bound by $C_{\epsilon,s,d}\int Y\,d\lambda$
before the scalar filters. Multiply by the absolute product of
their values at zero. This proves the full bound with the required
singular summand, without replacing the undivided top by (5).

## 3. Passing to the limits

We detail what survives despite the loss of orthogonality **after**
compression. For each unit take the marginals of $\rho_{N,1}$
on $c/e_N$ in $[0,\infty]$. Use the endpoint selection of Mixed §4.
In detail take weak limits by countable diagonalization, mark all
their atoms, the endpoints and a countable dense set, and extract
again for the masses of intervals with marked ends and either
convention. Near any unmarked end the limsup mass of a closed
strip is bounded by its limiting mass, arbitrarily small for a
sufficiently narrow strip. This gives approximation in the
limsup squared norm of (4) simultaneously for products of tests
by the sum of the corresponding marginal errors. This step
precedes either $H_t$.

For each marked simple test on a row of the fixed basis, each
sequence and each side of (4), form the measure in position by
summing squared entries of the **compressed** array by site
and integrating. These are finite positive measures with bounded
masses by (2)–(4) and Births (2). Add the singular trace measures
at level $t$ in the preceding paragraph. For this countable family
perform the same marking of the four position marginals with a
fixed seam, using $[0,d)$ in $[0,d]$. Approximation of any fixed
box by marked boxes now has cost bounded by the square roots of
the strip masses in Cauchy–Schwarz in (5), and the strip masses
themselves for the singular term. This needs no spatial
invariance of the moving rows.

Select for the resulting countable scalar coefficients on basis rows,
marked tests and boxes, countably dense continuous position tests and
a countable dense set of simple history multipliers in
$L^1(\lambda)$. Include the finite reference matrices and both
strata separately. The common bounds extend this to bounded Borel
history multipliers by (3), (6) and the singular bound. Extend the
boxes and heights by the strip estimates, using (6) on filter
differences even with a discontinuous box profile. Uniform
approximation applies on bounded filter sets. Continuous profiles
depending measurably on $A$ use approximation in
$L^1(\lambda; C(\mathbb T_d^4))$. The lower-level output rows
use the actual additional substitutions, which are bounded and
converge in the reference coordinates by Output density §3. The
cost of replacing them by their limits tends to zero by the same
$L^1$ estimate. The common unfiltered identification follows first
on smooth profiles from Births §2, then by uniform approximation.

Finally the increasing function
$F(b)=\lim_N\rho_{N,1}(\{0<c/e_N\le b\})$ exists by the selection.
The error of changing a low threshold from $b$ to $b'>b$ on
one line costs at most a constant times
$\sqrt{F(b')-F(b)}$ in the limit, by (6). This tends to zero as
both tend to zero. For open ends squeeze the strip by the closed
thresholds at half the smaller and twice the larger argument.
A bounded regulated transition between $b$ and $2b$ has the
same limit by this estimate. Apply the estimate separately in
both variables to obtain the independent limits for all four
assignments. At zero keep the whole kernel top in low-low.
The sum at every positive threshold is exactly the unfiltered
reading for the prescribed joint weight. This proves Theorem 2.

The proof controls one charged mark with two retained rows. It
does not estimate the single propagator with both ends retained,
an axial or odd insertion with its own fit, or an arbitrary slowly
increasing insertion level. It takes the cutoff limit first.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
