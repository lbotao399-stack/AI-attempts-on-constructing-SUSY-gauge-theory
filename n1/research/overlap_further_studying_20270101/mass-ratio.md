# The pure mass coefficient on the two schedules

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This addresses the normalization
question in [Variable calibration §4](../dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/B7-actual-variable-schedule-charged-calibration-PlusExact-and-all-rank-contact-dec31.md)
on the **original common bare law**. It supplies a second route to
the signal in addition to [the terminal estimate](terminal-four.md).
Use the joint hypotheses of [Matching §§1–3](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md)
and [Witness §1, (15)–(17)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md),
including their analytic inputs. In particular the two integrations
have identical spacing $a$, action, collar, zero mass, period and
physical AP signs. The A matrices are used even on an auxiliary
torus. An identification between different microscopic measures
does not follow from this argument.

**Result.** The positive ratio of the increasing-schedule
coefficient to the fixed-ratio coefficient is bounded above and
away from zero on the ordered tail. It is determined by one
separated ordinary **mass-sum** test on A. It converges on the
common selections of Matching. This also determines the full
normalized two-by-two finite matrix in the variable scheme from
the old one and Matching. No estimate on the sum of the variable
off-diagonal errors is needed for these conclusions.

## 1. Keep the physical volume factor

Number the old and increasing schemes $i=1,2$. Use their
respective depth $N_i$, reference spacing $a_0^i$, ratios
$L^i_{j+1}$, and terminal-to-fine slot weights $h^i_j$. Use the
same unweighted centered microscopic spin pair, including the
factor $1/2$ in the definition of the mass marks $v_\pm$.
The input units are reading vectors per unit physical volume as
in Matching. The reference at dimension three is level zero in
each scheme. A fixed conversion of input units is applied before
this calculation.

On the two charged components let $M_j^i$ be the forward matrices
of Matching (1). Write $m=v_++v_-$ in the common signed convention.
Use the finite symmetry and positivity assertions of Witness
Lemma 1 and Variable calibration §2 for this block. Specifically
\[
        (L^i_{j+1})^3 M_j^i m=\lambda_j^i m,\qquad
                        \lambda_j^i>0 .
\]
Only this eigenline is needed. For a real block with equal
diagonals and equal off-diagonals it follows by addition of the
entries and the positive leading scalar bound. If the overall
sign of the mass direction is reversed, reverse it at both ends.

Define finite matrices and scalars
\[
 \begin{aligned}
  C_i &= (h^i_{N_i})^{-2}(M^i_{N_i-1})^{-1}\cdots(M^i_0)^{-1},\\
  G_i &= \prod_{j=0}^{N_i-1}
             \big((L^i_{j+1})^3 M^i_j/\lambda_j^i\big),\\
  Z_i &= (a_0^i)^3 (h^i_{N_i})^{-2}
                        \left(\prod_j\lambda_j^i\right)^{-1}.
 \end{aligned}
\]
The product in $G_i$ has increasing indices from left to right.
Since $\prod L^i_{j+1}=a_0^i/a$,
\[
      a^3 C_i G_i=Z_i\,1,\qquad G_i m=m.                             \tag{1}
\]
For the site mark without an $a^{-3}$ inside its definition the
coefficient is $z_i=a Z_i$, since Matching uses $a^4 C_i$.
For the native stencil containing $a^{-3}$ the coefficient in
front of the physical Riemann sum is $Z_i$. Both ratios are
identical. A change of this convention at only one end would
change the ultraviolet power by one.

## 2. One positive direction is enough for this ratio

With $U=C_2^{-1}C_1$ on the charged block one has exactly
\[
       U m=u m,\qquad u=Z_1/Z_2>0,\qquad
                 G_2=u^{-1}U G_1 .                                  \tag{2}
\]
These equations follow by multiplying (1). In particular use
the **same** $\lambda$ eigenvalue on both pure columns of each
scheme. Fitting the pure-plus direction by scalar division
without the matrix $G_i$ would not give (1).

Take the common compact test $f$ of Matching §3 in the positive
half, separated from its reflection. Write
\[
   g_i=\operatorname{Re}\omega_{d,N}\big(
        \Theta O^i(m;f)\,O^i(m;f)\big) .
\]
Then $g_1=u^2 g_2$ at every common regulator because the two
mass sums differ by the positive scalar $u$ before integration.
Eventually $g_i>0$ by the limiting Gram estimates there. Hence
\[
                  \boxed{\quad \frac{Z_2}{Z_1}
                         =\sqrt{\frac{g_2}{g_1}} .\quad}              \tag{3}
\]
Taking real parts suffices even if no finite reflection positivity
is assumed. The ratio converges in the iterated sense when both
positive Gram readings converge. With the constants $c,C'$ of
Matching (6) it belongs to
$[\sqrt{c/C'},\sqrt{C'/c}]$ on the ordered tail. No varying
test scale, no same-chirality nonzero limit and no magnetic
measurement have been used. Strict positivity here concerns a
reflected mass sum. It cannot imply $\xi>0$ by itself.

For a proof using only the two scalar tests, choose $f$ at one
fixed small scale where both limiting mass sums have strictly
positive reflected norm. Existence follows by the free comparison
on the finite charged space in Matching §2. For that single
scale take the ordered limits and use continuity of the positive
square root. A ratio of two convergent positive numbers is being
taken **after** the scale is fixed. Even when the matrices $U$
themselves require further subselection, this argument fixes $u$.
For convergence of $G_2$ use the full matrix limit of Matching
and the old limit in Witness (15) in the last equality of (2).

As a consequence in the fixed-ratio running convention
$K_1=(\beta_0/\beta_{N_1})\prod\lambda_j^1$ with fixed $h^1$,
\[
           \beta_{N_1} Z_2=
             \frac{(a_0^1)^3\beta_0}{(h^1)^2 K_1}
                       \sqrt{g_2/g_1}.                              \tag{4}
\]
In particular the left side has a finite strictly positive limit
when the old running factors have the limits of Witness. Even
without using a value of this limit the two-sided bounds give
the order $1/\log(1/a)$ for $Z_2$. Equation (4) concerns the
complete product along this common schedule. It does not estimate
each factor of a variable-ratio running product separately.

## 3. Direct transfer of a lower bound and of the chiral direction

Take the fixed magnetic side **of the old estimate**
[Pair (1)–(4)](../mass_gap_20261227/gap_twisted_pair_dec27.md).
Keep the same profiles, fine lattice and bare parameters in the
two measurements. Give the two positive pure coefficients computed
on A to this same auxiliary lattice. For any common compensating
scalar $u^P$ and at each common stage,
\[
   e^{-u^P}\mathcal Z_P(f,g;Z_2)
      = (Z_2/Z_1)^2 e^{-u^P}\mathcal Z_P(f,g;Z_1).                    \tag{5}
\]
The right side follows by extracting the two numerical factors
from the same centered polynomial, including on singular
configurations. This also applies to the normalized pair where
defined. In particular the old lower bound on the compensated
pair transfers with the extra factor $c/C'$ and the upper
bound with $C'/c$. If also changing the scalar, include the
factor $e^{u^P_1-u^P_2}$ and use
[Functional (1)](../mass_gap_20261227/gap_periodic_functional_dec27.md)
where applicable. The argument transfers no estimate from one
physical side to a different side.

For the limiting field of the increasing scheme, (1)–(2) and
Matching (2) give
\[
       O^2(G_2 v_+;f)=(Z_2/Z_1)\,O^1(G_1 v_+;f).                    \tag{6}
\]
This statement holds as a cutoff insertion. Passing to the
common limit in separated words uses convergence of the finite
coordinates and of the ordinary matrix entries. Hence if the
old field obeys the chiral equation for the matched physical
charge, the new one does too. Its chiral square in those units
is $(\lim g_2/g_1)\xi_1$. For a fixed current normalization,
other observables involving $j$ such mass insertions scale by
$(Z_2/Z_1)^j$ before the limit when the same raw prescription
is used. This includes the singular index-four contributions.
It does not identify independently subtracted coincident products.

The application needs the actual fixed-ratio Pair bound on the
shared schedule and the reflected limits on A. If one only has
abstract variable bounds $a^{\pm\epsilon}$ on unrelated histories,
(3) supplies no estimate. In particular this comparison leaves
the common field and Ward estimates of the physical construction
in place.
