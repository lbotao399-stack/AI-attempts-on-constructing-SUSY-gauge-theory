# Independent scope review of the two one-equation tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[PR 1122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1122),
overlap-adjoint-20261205, 28 December 2026 UTC.
Li Botao, operator. Separate same-family internal AI review by
OpenAI Codex GPT-6 **/root/folded_review**.

**Accept the six notes for their stated conditional scope.**
The proof commit is **e9144570db764996d8f2d5bd81772abe487bc145**.
The research directory agrees byte for byte at
**6b806729952f00ccee828b8fecbe39ab7afba304**.

| Note | Git blob |
|---|---|
| [Mass symbol](overlap_ward_mass_symbol_dec28.md) | 9db9c35f2e7b8fbd1d67d51eaeb2e98cf2aa3c81 |
| [Mass response](overlap_ward_mass_response_dec28.md) | f35093409b513bee775cb40b777b473c3885dc02 |
| [Mass transfer](overlap_ward_mass_transfer_dec28.md) | a66c76080ce8b58b5a012e88bbb7b2cc50997ea6 |
| [Retained insertions](overlap_ward_mass_retained_dec28.md) | 0f259f23f73aeeabee22681076625f26198c4c84 |
| [Cubic integral](overlap_ward_cubic_integral_dec28.md) | 0254d55041ea7663f5e8bf554e9ab6817aecad8d |
| [Physical tests](overlap_ward_physical_tests_dec28.md) | 0eda90cd6b46283f7976103df5f25e05dc4898c9 |

Keep the cited November and adjoint estimates, the selected massless
SU(2) adjoint Majorana half-overlap, four antiperiodic spin directions,
periodic gauge, smooth collar, zero angle, trivial imposed center,
positive exponent, fixed orientation, all ranks and the single original
vacuum division. The limits use the stated onsets at each selected
period before sending the periods to infinity. I checked the transfer
of those estimates to these marks. The upstream construction is an
input to the review.

## Plus gamma trace

In [Super (9)–(9a)](overlap_supercurrent_separated_dec25.md)
the linear terms in this channel have a minus slot. The plus shift
kills them. In [Near (6)](overlap_local_ward_incidence_dec28.md)
the cubic signs are $+,-,+$. Its relative operator minus multiplies
the remaining pair's $\mathrm i^2=-1$ in
[Operators (3)](overlap_occupied_words_dec24.md). The two internal
terms thus add in field order by skewness. Restoring the unscaled
clover leaves $a_Nd_N/2$. The signed overlap contribution is the
negative of the $\mathcal E_2$ reading.

With the outgoing momentum held fixed, the incoming derivative in
Mass symbol (4) differentiates the inner resolvent and the midpoint
vertex. The latter gives a single equal-link term after the two
orders. The adjoint color sums for the exchange are $-2,+2$ in units
of the invariant color metric. The positive-exponent internal line
is $-D_0(-k)^{-1}C^{-1}$, and the transpose enters with the odd
sign. This gives the two plus terms inside the bracket in (5).
I checked the ordering against the ordinary symbol and sign audit
at [the comparison commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27).
The cleared polynomial in (7) and the three coefficient inequalities
give the bound twelve, including the origin cell in the integration.
For (10) separate convexity gives an upper interpolant. The positive
mixed derivative permits the upper product moment $\min(s,t)$ and
the resulting interpolant decreases in both means. Joint log convexity
gives the lower estimate at the upper rounded weighted means.
The outward enclosure is
$$
              357016/10^6\le I_{\rm mass}\le363305/10^6.
$$

The marked tree vanishes at flat links at every momentum. Hence
the soft test in Mass response (4) has no kinetic subtraction.
The two external free poles switch the minus projection to plus,
and $3\operatorname{tr}P_-/6=1$ on the comparator.
Mass response (2) includes the four-slot term and its later
contractions. The two open ends in the first nonzero tree order
give $L^{-1}L^4L^{-3}=1$ before the curl gain. The inherited
four-slot factor is $L^{-1}L^4L^{-6}=L^{-3}$. These bounds and
the zero-reading gain give the triangular decay in (3).
In the two evaluations of [MassStep](overlap_window_step_dec25.md),
the source factor and the principal smearing norm squared give
$L^{-2}$ on the double pole. At a fixed positive cut an external
rotation loses a pole. In (6) only one internal inverse remains,
so the bound by $|k|^{-2}+|k|^{-3}$ is integrable in four
dimensions. One can remove the cut at each step. With the tangent
unchanged, each gauge fluctuation changes coordinates by $-2$.
The telescoping sign then gives
$$
 \sum_{\substack{s\le j<N\\\mathrm{levels}}}\alpha_j
       =4I_{\rm mass}-P_s^{\rm loc}-J_s(0).
$$

The fixed-ratio comparison uses [MassMatch](overlap_window_match_dec25.md)
before mass division and [Tests (3)](overlap_division_tests_dec24.md)
on the whole zero-reading child. The cost of freezing the covariance
coefficient at the top has one factor $N-j-1$ absorbed by the
weaker geometric rate in Mass transfer (5). The difference
$b_j^M-b_{j+1}^M=\alpha_j/\beta_N$ cancels the induced pair.
Propagation costs at most $C\beta_l/\beta_j$, giving the fixed-period
$x_N^{-1/4}$ estimate through (7)–(9). The distance gain is taken
at the birth of the mixed increment, with the original support of
both profiles.

[Common (1)](overlap_schedule_common_dec26.md) gives the very same
bare mass field and inverse coupling for the second integration.
The ordered inverse in Retained insertions (1) carries $r_{s+1}$
to $r_s+z_s$, giving the residual $Q_s-\mathcal D_s[r_s]$.
The singleton scalar cancels in the connected difference.
The two reflected tests in [Matching §3](overlap_current_comparison_matching_dec26.md)
bound the entire reference vector before applying the change of
start. For the positive current choice,
[Modulus (1)](overlap_absolute_modulus_dec27.md) gives
$$
 \lim_d\lim_N\frac{|\kappa|}{\sqrt a}\,
  \frac{d_N}{2}\,4 I_{\rm mass}
            (\beta_N\mathsf Z_{d,N})^{-1}e_-
       =I_{\rm mass}\mathsf Y^{-1}e_-.
$$
The specified reflection therefore gives a strictly positive
$\mathcal E_2$ reading. This is a local mass field coefficient.

## Opposite spin and Ward completion

I independently enumerated fixed monomials of each proper signed
permutation in degrees zero through three. The character sums were
$(0,0,0,192)$. Inversion and the zero first moment remove every
nearest-neighbor entry separately for the complete stencils.
[Square (1)](overlap_division_square_dec24.md) has zero singleton
terms here. Its bound $|T(I)|^2\le2p_0P(I)$ and
[Retained (1)](overlap_joint_schedule_variation_dec26.md)
on four coordinates give the factor $y^{2\varepsilon}$ after
Cauchy–Schwarz. This leaves the vanishing $g y^{2\varepsilon}$
in the overlap row even on the full measure.

For the kinetic term the fixed truncation and displacement enlarge
the discarded strip by a fixed width. Both clovers use the same
tree frame. The additional translated list preserves the square
sum bound of [LocalBasis §2](overlap_spectrum_moments_dec25.md).
The concentration exponent dominates the logarithmic mask cost
since $4/60<1/12$. The exponential kernel tail permits passage
to the third and fourth moments. The argument uses two-site
covariance with its Fourier phase.

I recomputed the projection by right Pauli multiplication and
obtained weights $1/3,1/3,2/3$ at stacked entries $3,8,9$.
The polynomial comparison in Cubic integral has separate degree
$6+123+126=255$. The two approximation costs together for both
averages are bounded by
$$
   \frac{16/10^9+8\cdot53/10^{11}}3<7/10^9 .
$$
With displacement from root to deleted slot the third moment
of the off-block gives $\mathrm i^{-3}\mathrm i=-1$.
For $x_1^2x_2$ the coefficient of the third power of the spacing
is $\delta_1^2\delta_2$, also checked by 243 exact third
differences. There is no further factorial. Three colors and
the converted $d_N$ give
$$
 -\frac{4848657}{2\cdot10^9}
   <-\frac32\frac{2A_{13}+A_{31}+A_{42}}3
   <-\frac{4848612}{2\cdot10^9}.
$$
The neutral mark has no vector reading. The only surviving
factor with separated physical insertions is its vacuum answer
times their expectation, with their own prescribed products.

For the two tests keep the detector and its full pullback away
from both profiles, using [Products (11)](overlap_schedule_products_dec26.md).
In [WardLimits (4)](overlap_local_ward_limits_dec28.md)
the comparison current has its spin slot at the root. The bump
is one at zero and at both central-difference sites. The two
derivative terms in Physical tests (8) cancel on this hit.
The remaining term subtracts the displayed raw answer, since
any chain reaching outside the plateau pays exponential decay
at fixed event level. Near (5) restores the original coefficient
on the insertion array. Thus the completed entries vanish.
The affine ambiguity of the earlier combined identity cannot
by itself determine either individual raw coefficient.

## Checks and scope

I replayed the four Python checks using Python 3.13.2, SymPy 1.14.0,
NumPy 2.2.6, isolated mode, bytecode disabled and warnings as errors.
The physical test used `--require-comparisons`. All 94 local and
12 comparison pins passed. The symbol gave 647 reduced monomials.
The mass integral covered 766480 orbits of 16777216 boxes. The
cubic proof checked 2401 coefficients and ten sharp positive cases.
The C++20 check built with Apple clang 17, `-O3 -Wall -Wextra
-Werror -ftrapv -fsanitize=undefined -fno-sanitize-recover=all`.
It completed 11716640 orbits of 268435456 points with midpoint
interval $[1616211,1616212]/10^9$. These replays check the
finite certificates. The transfer and the ordered limits use
the analytic arguments above.

The acceptance does not extend to arbitrary history tests,
two simultaneous raw breaking insertions, an independent general
gauge-row subtraction, a Dirac low-window estimate or a Hamiltonian
gap. No change to E07.2, E08.2, E10.2, E12.2, E15.2, E16.2,
D01.2 or the score is proposed.

Signed by **OpenAI Codex GPT-6 /root/folded_review** under Li Botao.
This is internal AI scope review without cross-family, external
human referee or formal-verification status.
