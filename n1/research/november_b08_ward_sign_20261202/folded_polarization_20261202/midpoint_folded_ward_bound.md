# Complete folded Ward readers at the original clock and midpoint

Task `cliff40-16`, Issue 150, PR292, original Wilson–Majorana B08.3.3.
Human operator: 李博滔 / Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root`, 2026-12-02. Instruction revision:
`496b64b7c802cf87e13431a8b22630ea45a352a2`; scientific input:
`cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`.
The ordinary three-reader calculation was contributed by
`/root/null_reader_review` and independently checked by
`/root/transverse_physical_bound`. The two complete folding calculations
were supplied by `/root` and independently checked by both other authors
and `/root/null_reader_algebra`. The stronger current-relative bound
(18a)–(18d) and the magnetic midpoint constant (26) were contributed by
`/root/null_reader_algebra` and independently checked by `/root` and the
distinct reviewers. Internal AI review is recorded separately; it is
not human refereeing or formal verification.

**Result.** Exact adjunction of the complete physical source turns the
original signed Ward pairing into an ordinary positive-inner-product
pairing at either the original clock or the midpoint. The original-clock
reader uses a bounded full spectral multiplier and its squared norm has
an explicit nonnegative polarization subtraction, strictly positive when
`partial_0^c c_1` is nonzero. The midpoint
reader has an exact norm in three original current readings. Both have
the exact derivative null pairing, so their complete three-vector Gram
determinants give a signed-residual criterion without assuming a positive
Ward spin matrix or another unproved reader sign.

The full residual Gram comparison required by that criterion is still
unproved for the prescribed interacting family. No score is awarded.

## 1. Original domain, complete sources, and inherited positive baseline

Keep the physical parameters and clock

\[
m=-\frac12,\qquad \beta=4\log N,\qquad
3\mid N,\quad N\ge36,\quad t=N/3.
\tag{1}
\]

The original source theorem supplies the positive injective physical
transfer `T`, original partition `Z_N`, complete two-step marks
`T_chi`, `T_chi^E`, `T_chi^B`, and
`chi=chi^E+chi^B`. The complete marked form is

\[
\langle\Phi,\Psi\rangle_s
=\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\rm phys}
\left[T^{N-s-2}T_{\Phi_a}^{\dagger}T^{s-2}T_{\Psi_a}\right].
\tag{2}
\]

It is conjugate-linear in the first entry. Its ordinary squared norm
is `||Phi||_s^2=<Phi,Phi>_s`. All four output spinors are retained.
For mixed marks of different temporal support, put both on the common
four-step support: a two-step mark becomes `T T_Phi T`, whereas the
original centered derivative is exactly

\[
T_{\partial_0^c\Phi_a}^{(4)}
=\frac12[T^2,T_{\Phi_a}].
\tag{3}
\]

Replace both `2`'s in the exponents of (2) by `4` for those common
marks. This is the same form: the added adjacent transfers restore the
original total period. The corresponding complete Hilbert–Schmidt
vectors are `T^((s-4)/2) T_Phi^(4) T^((N-s-4)/2)`, with the same
divisor `N^3 Z_N`. These conventions include every derivative/source
cross term; they never pair two sources at incompatible cuts.

The original readers retain the notation of [the native slope proof][slope]:

\[
\begin{aligned}
c_2(t)&=\langle\chi,\chi\rangle_t,&
c_1(t)&=\langle\chi,\gamma_0\chi\rangle_t,\\
G_+&=-\partial_0^cc_2(t),&
W&=G_+c_2(t)+(\partial_0^cc_1(t))c_1(t).
\end{aligned}
\tag{4}
\]

That proof establishes, on every cutoff in (1),

\[
c_2>|c_1|,\qquad W>0,\qquad
G_+\ge\frac{W}{2c_2}>0,\qquad
\|\partial_0^c\chi\|_{N/2}^2>0.
\tag{5}
\]

No positivity of `G_+ I+(partial_0^c c_1) gamma_0` is assumed below.
The coefficients `G_+` and `partial_0^c c_1` are always evaluated after
the complete original integration at `t`, then held fixed in every
auxiliary form. They are not assigned separately to spectral pairs.
Their products therefore retain the independent original trace histories.

The entire heavy difference used below is written in full:

\[
(\partial_0^c+\tfrac34\gamma_0)\chi^E
-(\partial_0^c-\tfrac34\gamma_0)\chi^B.
\tag{6}
\]

It is the difference of the two complete heavy equations. All
differentiated-density, cubic, spatial Wilson, transported-curvature,
electric and magnetic terms, and all contacts, remain in it.
The inherited numerator identity [transverse], (7), (13), and
selfadjointness of the centered derivative give the exact equation

\[
\boxed{\begin{aligned}
\frac{P}{Z_N^2}={}&-\frac38W\\
&+\frac12\operatorname{Re}\left\langle\chi,
[G_+I+(\partial_0^cc_1)\gamma_0]\gamma_0
\big[(\partial_0^c+\tfrac34\gamma_0)\chi^E
 -(\partial_0^c-\tfrac34\gamma_0)\chi^B\big]\right\rangle_t.
\end{aligned}}
\tag{7}
\]

Indeed the derivative part of the pairing is `2P/Z_N^2` because
`chi^E-chi^B=2chi^E-chi` and the complete current null pairing is
`G_+(partial_0^c c_1)+(partial_0^c c_1)(-G_+)=0`.
The remaining part is exactly `3W/4`.

## 2. An ordinary three-reader comparison for the original spin slope

The full ordinary Gram of `chi`, `gamma_0 chi`, `partial_0^c chi` is

\[
\begin{pmatrix}
c_2&c_1&-G_+\\
c_1&c_2&\partial_0^cc_1\\
-G_+&\partial_0^cc_1&
\dfrac{c_2(t+2)+c_2(t-2)-2c_2(t)}4
\end{pmatrix}\succeq0.
\tag{8}
\]

Every entry follows directly from the common padded marks in (3).
In particular the bottom right entry is the exact squared centered
multiplier, not a continuum derivative estimate. Its determinant gives

\[
\begin{aligned}
\big[c_2\partial_0^cc_1+c_1G_+\big]^2
\le(c_2^2-c_1^2)
\left\{\frac{c_2[c_2(t+2)+c_2(t-2)-2c_2(t)]}4-G_+^2\right\}.
\end{aligned}
\tag{9}
\]

The braces are nonnegative by the `chi,partial_0^c chi` Gram minor.
Consequently

\[
\boxed{\begin{aligned}
G_+-|\partial_0^cc_1|\ge\frac1{c_2}\Bigg\{&G_+(c_2-|c_1|)\\
&-\sqrt{(c_2^2-c_1^2)
\left(\frac{c_2[c_2(t+2)+c_2(t-2)-2c_2(t)]}4-G_+^2\right)}\Bigg\}.
\end{aligned}}
\tag{10}
\]

In particular the entirely original-reader condition

\[
[c_2(t+2)+c_2(t-2)-2c_2(t)](c_2+|c_1|)<8G_+^2
\tag{11}
\]

implies `G_+>|partial_0^c c_1|`: square the two nonnegative terms in
the braces in (10), divide by `c_2-|c_1|>0`, and cancel `c_2>0`.
Condition (11) remains unproved for the physical family. The following
signed bounds do not require it.

## 3. Complete adjunction and the bounded fold at the original clock

The native full spinor adjunction is

\[
T_{\chi_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi_b}.
\tag{12}
\]

The real matrix `-C gamma_0` is symmetric, unitary, has square `I`,
and anticommutes with `gamma_0`. The electric and magnetic marks each
obey (12). The centered derivative and multiplication by `gamma_0`
each reverse its sign; doing both preserves it. Thus `chi`,
`gamma_0 partial_0^c chi`, and `gamma_0` times (6) all obey (12).
This argument uses the full adjunction only; it needs no parity-sector
restriction or choice of physical momentum.

For every ordered pair of positive eigenvalues, the complete bounded
reader is the following full spinor matrix element:

\[
\boxed{
\left[G_+I-(\partial_0^cc_1)
 \frac{\lambda_r^{N/3}-\lambda_s^{N/3}}
      {\lambda_r^{N/3}+\lambda_s^{N/3}}\gamma_0\right]_{ab}
\langle r|T_{\chi_b}|s\rangle.}
\tag{13}
\]

Every ordered pair and every output is kept. The denominator is strictly
positive; the ratio has modulus at most one, including the value zero
at equal eigenvalues. It is a bounded multiplier on the complete marked
Hilbert space, with norm at most `G_++|partial_0^c c_1|`. No inverse
transfer is introduced. The even scalar and odd gamma coefficient in
(13) preserve (12).

For every complete source `Psi` obeying (12), full forward/reverse
pairing proves

\[
\operatorname{Re}\langle\text{reader in (13)},\Psi\rangle_t
=\operatorname{Re}\langle\chi,
 [G_+I+(\partial_0^cc_1)\gamma_0]\Psi\rangle_t.
\tag{14}
\]

Here “reader in (13)” means precisely the complete mark defined by all
the displayed matrix elements, with the same padding and divisor in
(2). It is a test vector for the unchanged physical pairing; neither
physical current is redefined. Only real parts in (14) are equal in
general. The complex mixed contractions at the original clock remain.

To verify the sign, use the inherited full folded coefficients `b_j,a_j`,
energies `E_j=log(lambda_r/lambda_s)>0` and `h=N/6` from [slope],
(5)–(6). The reverse ordinary contraction is the complex conjugate of
the forward contraction; the reverse gamma contraction is its negative
conjugate. The real original weighted pair is therefore its midpoint
weight times twice the forward contraction with
`G_+ cosh(hE_j) I-(partial_0^c c_1) sinh(hE_j) gamma_0`.
The ordinary original-clock pair for (13) gives the same result because
the fraction in (13) is exactly `tanh(hE_j)`. This proves (14).
Equal-energy contributions are retained directly.

The exact original-clock squared norm is

\[
\boxed{\begin{aligned}
\|\text{reader in (13)}\|_t^2
={}&[G_+^2+(\partial_0^cc_1)^2]c_2
 +2G_+(\partial_0^cc_1)c_1\\
&-(\partial_0^cc_1)^2
 \sum_j\frac{b_j}{\cosh(hE_j)}.
\end{aligned}}
\tag{15}
\]

This follows by expanding the whole square and using
`cosh(hE) tanh(hE)^2=cosh(hE)-1/cosh(hE)`.
The complete polarization cost is thus subtracted with its exact sign.
The original current and midpoint readings bound that cost:

\[
\sum_j\frac{b_j}{\cosh(hE_j)}
\ge\frac{c_2(N/2)^2}{c_2(t)}>0.
\tag{16}
\]

Equation (16) is Cauchy–Schwarz applied to the complete sequences
`sqrt(b_j cosh(hE_j))` and `sqrt(b_j/cosh(hE_j))`.
The original-clock upper certificate is consequently

\[
\boxed{\begin{aligned}
\|\text{reader in (13)}\|_t^2\le{}&
[G_+^2+(\partial_0^cc_1)^2]c_2
 +2G_+(\partial_0^cc_1)c_1
 -\frac{(\partial_0^cc_1)^2c_2(N/2)^2}{c_2}.
\end{aligned}}
\tag{17}
\]

An additional bound is `sum_j b_j/cosh(hE_j)>=c_2-hG_+`:
termwise, `tanh(hE)<=h sinh(E)` gives
`cosh(hE)-1/cosh(hE)<=h sinh(E)sinh(hE)`.
The larger of the two lower bounds can be subtracted in (15).
No positivity is assigned separately to a signed summand of (17).
The whole right side is nonnegative because it bounds the full square.

Two crucial pairings are complex equalities:

\[
\boxed{\begin{aligned}
\langle\text{reader in (13)},\chi\rangle_t&=W,\\
\langle\text{reader in (13)},\gamma_0\partial_0^c\chi\rangle_t
&=G_+(\partial_0^cc_1)-(\partial_0^cc_1)G_+=0.
\end{aligned}}
\tag{18}
\]

For these self-readouts every forward spinor square is real.
The second contracted term in the last equality is exactly
`sum_j b_j sinh(E_j)sinh(hE_j)=G_+`.
Equation (18) does not extend the general real equality (14) to arbitrary
complex mixed sources. It also proves that the reader norm is at least
`W^2/c_2>0`.

### A proved bound relative to the original current

Use the entire physical transfer/parity basis of [the complete parity
theorem][parity], whose original density hypothesis `m>-1` holds in
(1), as checked in [the native companion](native_source_polarization.md).
All paired momentum orbits, parity classes and original transitions
remain. For each nonzero positive-energy pair its inherited coefficients
obey `a_j/b_j=+1` or `-1`. Equal-energy states keep their complete `b_j`
and have zero signed variables in the following expressions. A zero
`b_j` contributes zero without assigning a ratio.
Here each parity-resolved transition is a separate term, including
repeated positive energies. Opposite parity terms at the same positive
energy are not combined before (18a)–(18b). Their full sums, and all
final current readings, are unchanged by this retained multiplicity.

The complete variance and covariance identities are

\[
\begin{aligned}
&c_2^2-c_1^2-c_2\sum_j\frac{b_j}{\cosh(hE_j)}\\
&\quad=\sum_{i<j} b_i b_j\cosh(hE_i)\cosh(hE_j)
\left[\frac{a_i}{b_i}\tanh(hE_i)-\frac{a_j}{b_j}\tanh(hE_j)\right]^2,\\[2pt]
W&=\sum_{i<j} b_i b_j\cosh(hE_i)\cosh(hE_j)
\left[\frac{a_i}{b_i}\tanh(hE_i)-\frac{a_j}{b_j}\tanh(hE_j)\right]
\left[\frac{a_i}{b_i}\sinh E_i-\frac{a_j}{b_j}\sinh E_j\right].
\end{aligned}
\tag{18a}
\]

Each sum combines both independent ordered histories; there is no
additional factor one half. The first identity uses
`(a_j/b_j)^2=1` only on positive-energy pairs. The second uses exactly
`c_2 G_++c_1 partial_0^c c_1=W`. These are identities of the complete
integrated original readers.

The first signed variable in each difference is the increasing function
`tanh(h asinh(x))` of the second. For every real `x`,

\[
0<\frac{d}{dx}\tanh(h\operatorname{arsinh}x)
=\frac{h}{\sqrt{1+x^2}\cosh^2(h\operatorname{arsinh}x)}\le h.
\tag{18b}
\]

The mean-value inequality therefore bounds each variance term in (18a)
by `h` times its covariance term. Every covariance term is nonnegative.
The original neighboring-time traces dominate their complete sums.
Together with (16), this proves the native current-relative estimate

\[
\boxed{
0\le c_2^2-c_1^2-c_2\sum_j\frac{b_j}{\cosh(hE_j)}
\le\min\{hW,\ c_2^2-c_1^2-c_2(N/2)^2\}.}
\tag{18c}
\]

Multiplying (15) by `c_2` and subtracting `W^2` gives exactly
`(partial_0^c c_1)^2` times the middle expression in (18c).
In particular the original-clock folded reader satisfies

\[
\boxed{
\frac{W^2}{c_2}
\le\|\text{reader in (13)}\|_t^2
\le\frac{W[W+(N/6)(\partial_0^cc_1)^2]}{c_2}.}
\tag{18d}
\]

This is an actual original-current relative estimate for every cutoff
in (1). It introduces no coupling threshold, alternate partition,
positive Ward-matrix premise, or exponential conversion factor.

## 4. Exact midpoint fold and its complete norm

At the auxiliary midpoint the reader is instead

\[
\boxed{
\left[G_+\cosh\!\left(\frac N6\log\frac{\lambda_r}{\lambda_s}\right)I
-(\partial_0^cc_1)
 \sinh\!\left(\frac N6\log\frac{\lambda_r}{\lambda_s}\right)\gamma_0
\right]_{ab}\langle r|T_{\chi_b}|s\rangle.}
\tag{19}
\]

It too preserves the full adjunction. It has an equivalent expression
using only positive surrounding transfer powers. Its complete
Hilbert–Schmidt vector, in four-step padding, is

\[
\begin{aligned}
\frac12\Big[&
[G_+I+(\partial_0^cc_1)\gamma_0]_{ab}
 T^{N/12-2}(TT_{\chi_b}T)T^{5N/12-2}\\
&+[G_+I-(\partial_0^cc_1)\gamma_0]_{ab}
 T^{5N/12-2}(TT_{\chi_b}T)T^{N/12-2}\Big].
\end{aligned}
\tag{20}
\]

The smallest exponent is `N/12-2>=1`. Thus (19) requires no inverse
transfer even though the separate hyperbolic coefficient is unbounded.
Every complete source trace is at a positive cut. For odd admitted `N`,
positive functional calculus defines the auxiliary half-integer cuts;
the physical Ward clock in (1) is unchanged.

For every complete source obeying (12),

\[
\boxed{
\langle\text{reader in (19)},\Psi\rangle_{N/2}
=\operatorname{Re}\langle\chi,
[G_+I+(\partial_0^cc_1)\gamma_0]\Psi\rangle_t.}
\tag{21}
\]

Unlike the original-clock mixed pairing, the entire midpoint pairing
of two equally signed adjunction sources is real. On a reversed pair
it is the complex conjugate with the same midpoint weight. Equivalently,
conjugation, cyclicity of the full trace and the symmetric matrix in
(12) prove the same statement. Hence (21) is a complex equality to a
real value, not an assertion that the original mixed pairing is real.

Expansion of the full square in (19), using
`cosh(hE)^2=(cosh(2hE)+1)/2`,
`sinh(hE)^2=(cosh(2hE)-1)/2`, and
`2sinh(hE)cosh(hE)=sinh(2hE)`, gives

\[
\boxed{\begin{aligned}
\|\text{reader in (19)}\|_{N/2}^2
={}&\frac{G_+^2+(\partial_0^cc_1)^2}{2}\,c_2(N/6)\\
&+\frac{G_+^2-(\partial_0^cc_1)^2}{2}\,c_2(N/2)
 +G_+(\partial_0^cc_1)c_1(N/6).
\end{aligned}}
\tag{22}
\]

The coefficient of `c_2(N/2)` can be negative. Only the entire displayed
square is nonnegative. Equal-eigenvalue states contribute their full
`G_+^2 b_j`. The scalar coefficients in (22) remain the independently
integrated original-clock readings of (4), not readings at `N/6`.

The two complete pairings are

\[
\boxed{\begin{aligned}
\langle\text{reader in (19)},\chi\rangle_{N/2}&=W,\\
\langle\text{reader in (19)},\gamma_0\partial_0^c\chi\rangle_{N/2}&=0.
\end{aligned}}
\tag{23}
\]

Thus (22) is strictly positive and at least `W^2/c_2(N/2)`.
All midpoint pairings in (23) are genuinely complex equalities, by
the reality proof preceding (22).

## 5. Full Gram bounds for the unchanged signed residual

At the original clock form the complete Hermitian Gram of the reader
in (13), `gamma_0 partial_0^c chi`, and `gamma_0` times the complete
source (6). Its first/second entry is exactly zero by (18).
Nonnegativity of its determinant gives

\[
\begin{aligned}
&\left|\left\langle\text{reader in (13)},\gamma_0
 [(\partial_0^c+\tfrac34\gamma_0)\chi^E
  -(\partial_0^c-\tfrac34\gamma_0)\chi^B]\right\rangle_t\right|^2\\
&\quad\le\|\text{reader in (13)}\|_t^2
\left\{
\| (\partial_0^c+\tfrac34\gamma_0)\chi^E
  -(\partial_0^c-\tfrac34\gamma_0)\chi^B\|_t^2
-\frac{\left|\left\langle\partial_0^c\chi,
 (\partial_0^c+\tfrac34\gamma_0)\chi^E
 -(\partial_0^c-\tfrac34\gamma_0)\chi^B\right\rangle_t\right|^2}
 {\|\partial_0^c\chi\|_t^2}
\right\}.
\end{aligned}
\tag{24}
\]

The derivative norm is strictly positive by the physical noncommutation
in [slope] and injectivity of the surrounding transfer powers. The
braces are the full two-source Gram determinant divided by that norm;
every mixed term, including its imaginary part, remains. The proof
uses the determinant of the three complete vectors. It makes no change
to either physical source or any physical state.

Exactly the same inequality holds with the reader in (19) and all
three norms and pairings at `N/2`. There the mixed pairings are real by
their equally negative adjunction; their absolute squares are retained
in the formula. The strict derivative denominator was proved in (5).

Combining (7), (14) or (21), and (24) gives the following precise
sufficient condition: **the entire right side of (24), at either one
of its two stated cuts, is less than `9W^2/16`.** Under that condition,

\[
\frac P{Z_N^2}
\le-\frac38W
+\frac12\sqrt{\text{entire right side of (24)}}<0.
\tag{25}
\]

For the original-clock version the explicit upper certificate (17)
can replace the first factor. The midpoint first factor is exactly
(22). These two alternative tests may be compared; no universal
ordering between their products is assumed. Neither requires the
spin slope condition (11), `G_+>|partial_0^c c_1|`, or positivity of
another signed derivative form. Their baseline `W>0` is already an
actual theorem for (1).

In particular the proved relative reader bound (18d) gives a sufficient
condition entirely at the original clock:

\[
\boxed{\begin{aligned}
&\| (\partial_0^c+\tfrac34\gamma_0)\chi^E
  -(\partial_0^c-\tfrac34\gamma_0)\chi^B\|_t^2\\
&\quad-\frac{\left|\left\langle\partial_0^c\chi,
 (\partial_0^c+\tfrac34\gamma_0)\chi^E
 -(\partial_0^c-\tfrac34\gamma_0)\chi^B\right\rangle_t\right|^2}
 {\|\partial_0^c\chi\|_t^2}
<\frac{9c_2W}{16[W+(N/6)(\partial_0^cc_1)^2]}.
\end{aligned}}
\tag{25a}
\]

Every denominator in (25a) is already proved strictly positive.
The left side remains the full residual Gram determinant divided by
the full derivative norm. It has not been bounded by this right side
for the original interacting theory.

## 6. What the native magnetic bound supplies, and what remains signed

The original color–fermion contraction [magnetic], (12), (15)–(16),
keeps the exact two-step mark `T_chi^B=T widehat_chi^B T` and bounds
each of its two complete contact endpoints by `48` in the original
normalization. At the midpoint this gives the additional actual bound

\[
\boxed{
\|\partial_0^c\chi^B\|_{N/2}^2
\le\frac{1536}{(N+4)^2}
 \left(\frac{N-4}{N+4}\right)^{(N-4)/4}
\le\frac{1572864}{9765625}.}
\tag{26}
\]

For completeness put `x=min(lambda_r,lambda_s)/max(lambda_r,lambda_s)`
only in this scalar maximization. The full pair weight divided by
`max(lambda_r,lambda_s)^N` is
`x^(N/2-2)(1-x^2)^2/4`. Its derivative is exactly

\[
\frac18x^{N/2-3}(1-x^2)[(N-4)-(N+4)x^2].
\tag{27}
\]

The unique interior maximum is at `x^2=(N-4)/(N+4)`. Multiplication by
the two unchanged contact bounds `48+48` gives the first inequality
in (26). The scalar function decreases with `N` on `0<=x<=1`, and its
exact value at `N=36` gives the final rational bound. No field-independent
spectral gap is used.

This absolute estimate does not pay the current-relative Gram bound
in (24). The exact expansion

\[
(\partial_0^c+\tfrac34\gamma_0)\chi^E
-(\partial_0^c-\tfrac34\gamma_0)\chi^B
=\partial_0^c\chi-2\partial_0^c\chi^B+\tfrac34\gamma_0\chi
\tag{28}
\]

shows why the signed magnetic interference matters. As an exact algebraic
diagnostic, if `partial_0^c chi^B=0`, then `P=0` by (7), (18), or (23).
The full two-source determinant in (24) becomes, at the chosen cut,

\[
\frac9{16}\left[
\|\partial_0^c\chi\|^2\|\chi\|^2
-|\langle\partial_0^c\chi,\gamma_0\chi\rangle|^2\right].
\tag{29}
\]

The full Gram of the reader, `chi`, and `gamma_0 partial_0^c chi`,
with the exact pairings `W` and zero, forces (24)'s right side in
this diagnostic to be at least `9W^2/16`. Thus adding only an unsigned
magnetic norm upper bound to that baseline cannot prove the strict
inequality in (25). For the actual complete source the mixed
derivative–magnetic–current correlations in (24) must be controlled
with their signs. The hypothesis of this diagnostic is not asserted
for the original interacting theory.

## 7. Prior work, verification, and unchanged acceptance

The [earlier null-reader note][oldordinary] already contains an
ordinary-metric alternative to a positive Ward-weight argument.
Its required positive signed form is
`<partial_0^c chi,[G_+I+(partial_0^c c_1)gamma_0]partial_0^c chi>_t`,
whose sign it does not prove. The [complete opposite-cut refit][opposite]
instead assumes `G_+>|partial_0^c c_1|` explicitly. The new statements
here are the exact bounded original-clock fold (13)–(18), the complete
midpoint fold and norm (19)–(23), and their full Gram criterion with the
already proved positive `W`. Ordinary Cauchy–Schwarz, the inherited
adjunction, and opposite thermal transport are not claimed as new.

The adjacent exact verifier imports only the pinned matrix-building
helpers of the prior slope verifier; it does not rerun or count that
verifier's old test groups. It checks full native four-state/four-output
sources, both thermal orientations, equal energies, odd-period auxiliary
cuts, complex mixed source contractions, both Ward histories, the two
reader norms and exact nulls, the original-clock Gram ellipse, the
unconditional full Gram bounds, and positive, zero and negative signed
numerator fixtures. In particular it retains negative-numerator examples
with an indefinite Ward matrix; these demonstrate the stated algebraic
scope, not the sign of the Wilson gauge integral.

The executed author command, from this directory, is:

```sh
python3 -I -B verify_midpoint_folded_ward_bound.py \
  --source-cache /workspace/scratch/5efe8a5d4b15/source-cache \
  --output midpoint_folded_ward_receipt.json
```

It passes **2,988 exact assertions** on 27 complete four-state,
four-output fixtures and 6,912 independent ordered Ward-history pairs.
The fixtures include 12 indefinite, 3 semidefinite and 12 positive Ward
matrices; each folding criterion certifies six negative examples with
an indefinite Ward matrix. Three original-clock folded heavy pairings
and six original-clock residual Gram cross terms are nonreal, checking
the distinction between the real Ward functional and the full complex
absolute squares. Nine fixtures have odd periods, and three retain
nonzero equal-energy source contributions. All nine immutable source
audits pass. These counts include algebra and provenance assertions;
they are not counts of physical integrals or new theorems.

All immutable inputs are bound by complete bytes, SHA256 and Git blobs.
The November [Calibration.lean][calibration] requirement of the actual
marked and vacuum density on the same run is retained. No QCD mass
theorem is imported. All physical source orders, gauge and Majorana
variables, contacts, both thermal orientations and independent history
products remain. There is no gauge quadrature, Lean verification,
cutoff-uniform residual certificate or score increase in this packet.

The exact unpaid condition remains

\[
P_N(-1/2,4\log N)<0\qquad(3\mid N,\ N\ge36).
\tag{30}
\]

[slope]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/spectral_reader_slope.md
[transverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/transverse_heavy_residual.md
[magnetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md
[oldordinary]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c851d09810471aafb3c927d4d61b08db0e80c834/n1/research/openai_november_reproduction_20261201/rg/WARD_READER_NULL_DIRECTION.md
[opposite]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c10364a0abfb281db807ac599dd32e61ef0a7814/n1/research/november_b08_ward_sign_20261202/opposite_cut_refit/full_opposite_cut_refit.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
[parity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/parity/complete_physical_parity_resolution.md
