# Genuine separated odd-source Cauchy in the strict subpole window: the limit is zero

Base result is #53's [signed subpole chessboard theorem, (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md).
Native gauge projection and coherent temporal orientations are at
[#268, 67167043](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/67167043b2f05b73e0702288bc2166124b533887/n1/research/openai_november_reproduction_20261201/finite_interfaces/original_graded_clover_reflection.md).
This upgrades the companion separated boundedness to actual convergence
for an interacting source subfamily, but **not** to an interacting
massless limit. The strict subpole regime gives a vanishing odd sector.

## Regime and claim

At fixed physical period \(\mathcal L\), use spacing \(a=\mathcal
L/N\) on the four-dimensional cubic torus with all periods N; use
\(\beta=4\log N/K\), fixed \(K>0\), and \(m\in[-b/\beta,0]\) for a
fixed \(b<b_{\rm pole}\) as in #53. Use the compatible cubes
\(\sqrt\beta\le \ell\le2\sqrt\beta\), \(N/\ell\) even (for instance
the cofinal sequence \(N=3\cdot 2^j\)). Keep the exact physical
temporal AP and any admissible real spatial seams.

Take a fixed finite sequence of native local source slots, each with
uniformly bounded fine support about its base and fixed degree in
Majorana variables; the local coefficient functions have bounds
by fixed powers of \(a^{-1}\) and \(\beta\). This includes the
original full four-spinor clover (electric and magnetic leaves)
and finite localized stress words with explicit contacts where their
original gauge/Berezin polynomials obey this bound. Multiple literal
pins within one slot must be combined into its actual coherent
source, with all contacts; the hypothesis is an odd **total parity
of some slot**, not a particular term after an incorrect operator
product. Marked supports in different slots have distinct temporal
coordinates separated by a fixed positive physical torus distance.
Smear using the actual cell measure \(a^{4k}\sum_{\mathbf x}\) on a
fixed compact subset of this strictly separated set. Reflection
pairs may have both time orientations and have all slots within
their allowed separated domains.

For every such word with at least one odd slot, for suitable constants
\(C,p,c,c'>0\), independent of the chosen positions,
\[
 |\omega_{N}(O_1\cdots O_k)|
 \le C a^{-p}\beta^p\,
 \big(e^{-c\,d_{\min}/\beta}+e^{-c'\beta^2}\big),
 \tag{1}
\]
where \(d_{\min}\) is the least lattice distance between the distinct
Berezin supports (at least \(\delta/a-O(1)\)). The source expectation
is the actual normalized signed original, not an absolute-Pfaffian
expectation. In particular these smeared correlators converge to zero
faster than every fixed power of \(a\) along the sequence, and so are
Cauchy in every separated compact test box. The constants may depend
on degree, source support, normalization powers and strict margin.
The statement includes any separated reflected Gram entries with an
odd slot, not only scalar current autocorrelations.

## Proof

The exact #53 event \(\mathcal G\) of no bad cube has on every gauge field
positive orientation and an inverse bound \(\|D_{m,s}^{-1}\|\le C_0\beta\).
It is common to all stated masses and seams. This event does not
contain the flat gauge field even at m=0: on each open cube one can
remove the local spin seam, and the constant color/spin vector has
zero internal W+lambda D0*D0 form, so the cube is marked. The free
AP singular scale pi/N at that field is not replaced by 1/beta.
Write \(f(x)\) for the
graph distance on the periodic torus from a fixed Berezin slot
support \(S\). This scalar function is 1-Lipschitz on every translated
Wilson hop and respects the temporal AP seam; all seam factors have
norm one. The actual Dirac matrix has uniformly bounded degree,
range one, and bounded coefficients. Hence
\[
 \|e^{\lambda f}D_{m,s}e^{-\lambda f}-D_{m,s}\|
 \le C_1(e^\lambda-1)
\]
by a row/column block Schur test. At \(\lambda=c_0/\beta\), choose a
fixed small positive \(c_0\) so that the norm of the perturbation
times \(C_0\beta\) is at most one half. The Neumann inverse gives
\(\|e^{\lambda f}D_{m,s}^{-1}e^{-\lambda f}\|\le2 C_0\beta\).
Compress to a target slot \(S'\), on which \(f\ge d(S',S)\), and to
\(S\), on which \(f=0\). This gives
\[
 \|\mathbf1_{S'}D_{m,s}^{-1}\mathbf1_S\|
 \le2C_0\beta\,e^{-c_0 d(S',S)/\beta}.
\]
The same bound holds for the Majorana contraction \((CD)^{-1}\)
after multiplication by local charge conjugation on the appropriate
end (or transpose, exchanging endpoints). The argument does not
assume accretivity of \(D\) itself on the signed interval.

On \(\mathcal G\) evaluate the Berezin fixed-field coefficient as its
positive Pfaffian times the exact Wick sum. Odd total degree is zero.
For even degree \(2r\), an odd slot in each nonzero monomial cannot
pair every Majorana variable inside itself. At least one Wick edge
joins distinct slots, so its contraction has the displayed
\(C\beta e^{-c_0 d_{\min}/\beta}\) bound, and each other pair costs
at most \(C\beta\). There are finitely many pairings independent of
N; the finite gauge coefficient bounds cover all actual time-oriented
electric leaves, although those involve gauge links before or after
the Berezin time. The same reasoning applies to exact local contact
terms, with whatever degree their own literal coefficients carry;
an odd slot remains odd under the source map. The positive Pfaffian
mass on \(\mathcal G\) divided by the actual \(Z_{m,s}\) is bounded
by the total lifted ratio \(1+C e^{-c'\beta^2}\), completing the first
term of (1).

On the complement do **not** divide by the background Pfaffian or
use a Dirac inverse. Each literal degree-\(2r\) coefficient is bounded
by its undivided complementary comass \(F_r\) times the bounded source
prefactors. #53 bounds
\[
 Z_{m,s}^{-1}\!\int_{\mathcal G^c}\!
        e^{-\beta E_{\rm g}} F_r(m,s)\,dU
 \ \le\ C(\beta/c)^r e^{-c'\beta^2}.
\]
Taking the sum over finitely many complete source coefficients proves
the second term of (1). This bound remains valid at a singular
original Majorana matrix. With \(\beta\) logarithmic in \(1/a\) and
\(d_{\min}\ge\delta/a-O(1)\), each right-hand side tends to zero
faster than \(a^q\) for every fixed \(q\). Lattice-sampled smearing has
uniform bounded total cell mass on each fixed-period compact set,
so the same rates hold after smearing, including off-diagonal
reflected ordered words. Cauchy across adjacent geometric cutoffs
now holds by the triangle inequality; no comparison of two
different Pfaffian densities is needed.

## Constraint on the existence route

The strict subpole supplier does more than miss a useful lower bound:
it makes all odd native separated slot contributions vanish under
any fixed polynomial physical scaling. The regulated OS norm of
an odd history supported on the admitted fully separated core
therefore goes to zero (its reflected word contains odd slots).
Pure even gauge correlations may still have nontrivial limits;
nothing here excludes even composites through internal fermion
contractions. Contact distributions or physically nonlocal dressed
marks are not constrained by this statement. A nontrivial fermionic
sector in the intended Wilson–Majorana SYM witness needs new
estimates outside this uniform strict subpole spectral conditioning,
or an explicit alternative prescription demonstrating a genuine
separated physical fermion operator. Do not count this vanishing
subfamily as the desired X3/X4b gate closure or as score credit.
