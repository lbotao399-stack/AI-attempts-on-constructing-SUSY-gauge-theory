# Thermal-cut bootstrap: an exact placement diagnostic

29 November 2026, UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/force_signed_comparison`. Task cliff40-15,
Issue 149, original Wilson--Majorana B08.3. Scientific input: PR 221,
commit `673c63e3422c158c5b1def06541a77e08d8e5579`, tree
`d20727d58ed1eeb38ec66d001dd252f1268a8dfb`.

**Scope.** This diagnostic proves a balanced thermal-commutator
inequality and tests its proposed use on adjacent commutators. The
test retains two nonzero orientation terms, both canonical source
orders, a noncommuting auxiliary fermion density, and both thermal
arcs. It does not compute or bound the original Wilson integral.
It does not reject cancellation of the complete physical force,
magnetic and current terms in PR 221, equation (10).

The physical problem keeps all original links, all `6N^3` canonical
modes, all their occupations and all four spinor outputs. The finite
matrices in section 3 are an explicitly different auxiliary algebra,
not a replacement or restriction of that physical system. No new
physical estimate or original scored leaf is claimed.

## 1. The positive moment is at the completed-column cut

The actual positive normalization is

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\qquad t=N/3.
\tag{1}
\]

The established spatial moment [1, equation (23)] multiplies this
completed column on its outside by
`(1-tr(U_p)/2)^(1/2)`. Its positive measure is the squared norm of
that column at the displayed Hilbert--Schmidt cut. The native source
in [2, equations (7a)--(7e)] instead has its transported link errors
inside the two-step mark, with the entire ordered fermion source
between them.

A new analogous moment for the complete linked column would control
a bad region at the outside cut of that linked column. It would not,
by itself, control a bad region defined by the internal marked
plaquettes. Translating the entire thermal pairing translates both
sources and the cuts together; it does not change those relative
positions. Moving just a multiplication through the actual arc gives
the exact additional term

\[
T^{(t-2)/2}f
=fT^{(t-2)/2}+[T^{(t-2)/2},f].
\tag{2}
\]

Here `f` is the proposed gauge multiplication at the marked location.
Its commutator in (2) must be retained. There is no identified
bounded multiplication on the completed column which replaces it.
For an integer arc length, the corresponding exact identity is

\[
[T^n,f]=\sum_{r=0}^{n-1}T^r[T,f]T^{n-1-r}.
\tag{3}
\]

Neither identity replaces the original coherent source by a scalar.
In particular, the known source contacts [3] are generated when the
ordered row is moved along with the thermal power.

Thus the proposed good-region/bad-region absorption requires two
additional proved facts: a moment for the complete linked column at
the proposed cut, and a comparison of the completed whole marks on
the good region at that same cut. No such good-region comparison was
proved here. A component inequality for adjacent curvature vectors,
before the endpoint, site, color and full source sums, does not give
that comparison. No coefficient smaller than one multiplying the
unknown whole physical remainder follows from this bootstrap.

There is a second distinction even if both moments are proved at the
same completed cut. Use a scalar gauge multiplication `0 <= f <= 1`
for the bad region there. In the following display the norm and
Hilbert--Schmidt inner product include all four original source
outputs; the two columns are the entire original linked and full
electric-plus-magnetic columns. Cauchy--Schwarz gives

\[
\begin{aligned}
&\frac{\left|\left\langle
 f^{1/2}[\text{whole linked column}],
 f^{1/2}[\text{whole current column}]
 \right\rangle\right|}
 {\|\text{whole current column}\|_2^2}\\
&\le
\frac{\|f^{1/2}[\text{whole linked column}]\|_2}
 {\|\text{whole linked column}\|_2}
\frac{\|f^{1/2}[\text{whole current column}]\|_2}
 {\|\text{whole current column}\|_2}
\frac{\|\text{whole linked column}\|_2}
 {\|\text{whole current column}\|_2}.
\end{aligned}
\tag{3a}
\]

The zero linked column is trivial; otherwise every denominator in
(3a) is positive. The last factor is a norm ratio, not the signed
residual ratio. It cannot be absorbed into the latter merely because
the first two normalized moments are small.

A sufficient conditional route would instead prove a good-region
**squared-norm** comparison with the whole current and a linked
bad-region normalized squared moment strictly below one, both at
this same cut. The exact decomposition

\[
\begin{aligned}
\|\text{whole linked column}\|_2^2
={}&\|(1-f)^{1/2}[\text{whole linked column}]\|_2^2\\
&+\|f^{1/2}[\text{whole linked column}]\|_2^2
\end{aligned}
\tag{3b}
\]

would then give

\[
\frac{\|\text{whole linked column}\|_2}
 {\|\text{whole current column}\|_2}
\le
\left[
\frac{\text{good-region squared-norm comparison coefficient}}
 {1-\text{linked bad-region normalized squared-moment bound}}
\right]^{1/2}.
\tag{3c}
\]

In (3c), the numerator means a proved upper coefficient multiplying
the entire full-current norm squared in the good-region comparison;
the denominator subtracts a proved upper bound on the linked
bad-region norm squared divided by the whole linked norm squared.
Neither coefficient has been established here. This is a sufficient
research route, not an additional acceptance requirement and not a
proved physical estimate.

## 2. A genuine balanced thermal-commutator inequality

Let `T` be a bounded positive compact operator and `U` a bounded
operator on its complete Hilbert space. This paragraph is an operator
lemma; it does not alter the original physical space. Let `n` be a
positive integer and let the real powers `p,q` satisfy
`p,q >= (n-1)/2`. Whenever the right side is Hilbert--Schmidt,

\[
\boxed{
\left\|T^p[U,T]T^q\right\|_2
\le\frac1n
\left\|
T^{p-(n-1)/2}[U,T^n]T^{q-(n-1)/2}
\right\|_2.}
\tag{4}
\]

For any two nonnegative spectral values `lambda,mu`, pairing the
outer terms of the finite sum gives the exact identity

\[
\begin{aligned}
&\sum_{r=0}^{n-1}\lambda^r\mu^{n-1-r}
-n(\lambda\mu)^{(n-1)/2}\\
&=\sum_{r=0}^{\lfloor(n-2)/2\rfloor}
(\lambda\mu)^r
\left(\lambda^{(n-1-2r)/2}
-\mu^{(n-1-2r)/2}\right)^2\ge0.
\end{aligned}
\tag{5}
\]

The sum on the right is empty for `n=1`. Since

\[
\lambda^n-\mu^n
=(\lambda-\mu)\sum_{r=0}^{n-1}\lambda^r\mu^{n-1-r},
\tag{6}
\]

(5)--(6) imply

\[
|\lambda-\mu|\lambda^p\mu^q
\le\frac1n|\lambda^n-\mu^n|
\lambda^{p-(n-1)/2}\mu^{q-(n-1)/2}.
\tag{7}
\]

Apply (7) to every matrix element of `U` in a complete eigenbasis
of `T`, square and sum. This proves (4). The Hilbert--Schmidt
assumption on its right gives convergence of the left sum. Zero
spectral values follow directly or by continuity. No finite spectral
replacement is involved in this proof.

The factor `1/n` has a specific placement requirement: both balancing
powers flank the same commutator. In the actual adjacent pair

\[
[U_e,T][T,U_e^{-1}],
\tag{8}
\]

the intermediate transfer index has no long thermal power. The
original long arcs occur outside the pair and the ordered source.
Equation (4) consequently cannot be applied to either factor in
(8) with a large `n` at its actual location. Section 3 checks that
this is a substantive obstruction to arc-only suppression.

## 3. Exact finite test with two orientations and both source orders

Only in this section, use two auxiliary two-dimensional gauge
factors and the complete two-state Fock space of one auxiliary
complex fermion. Every one of their eight product states is kept.
The full auxiliary one-mode density is `diag(2,1)`; it has the
canonical form `det(2) Gamma(1/2)` and does not commute with the
annihilator. The following matrices define the test completely:

\[
\begin{aligned}
K&=\operatorname{diag}(1,1/2)\otimes
   \operatorname{diag}(1,1/3)\otimes I_2,\\
T&=\operatorname{diag}(1,1/2)\otimes
   \operatorname{diag}(1,1/3)\otimes\operatorname{diag}(2,1),\\
c&=I_4\otimes\begin{pmatrix}0&1\\0&0\end{pmatrix},\\
U_e&=\begin{pmatrix}0&1\\1&0\end{pmatrix}\otimes I_2\otimes I_2,
\qquad
U_b=I_2\otimes\begin{pmatrix}0&1\\1&0\end{pmatrix}\otimes I_2.
\end{aligned}
\tag{9}
\]

The two link operators commute, are unitary, and are each their own
inverse. The exact annihilator and creator boundary rows are

\[
\begin{aligned}
&(I_4\otimes\operatorname{diag}(\sqrt2,1))\,c\,
 (I_4\otimes\operatorname{diag}(1/\sqrt2,1))=\sqrt2c,\\
&(I_4\otimes\operatorname{diag}(1/\sqrt2,1))\,c^\dagger\,
 (I_4\otimes\operatorname{diag}(\sqrt2,1))=\sqrt2c^\dagger.
\end{aligned}
\tag{10}
\]

They are used in these distinct orders. For example, the middle
coherent sources are `c diag(2,1)` and `diag(2,1)c^dagger`, whereas
the two reversed products are different. The auxiliary two-step
test current obtained with these exact middle orders is

\[
\begin{aligned}
&(I_4\otimes\operatorname{diag}(\sqrt2,1))K
\left[c(I_4\otimes\operatorname{diag}(2,1))
 +(I_4\otimes\operatorname{diag}(2,1))c^\dagger\right]K
(I_4\otimes\operatorname{diag}(\sqrt2,1))\\
&\qquad=\sqrt2\,\operatorname{diag}(1,1/4)
\otimes\operatorname{diag}(1,1/9)
\otimes\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\end{aligned}
\tag{11}
\]

This test current is not the original Wilson `chi`. In particular,
no magnetic source, Wilson bilinear force, four-gluino insertion,
original color trace or original spinor contraction is identified
with (11).

Both orientation squares are nonzero and are calculated exactly:

\[
\begin{aligned}
[U_e,T][T,U_e^{-1}]
&=\frac14 I_2\otimes\operatorname{diag}(1,1/9)
\otimes\operatorname{diag}(4,1),\\
[U_b^{-1},T][T,U_b]
&=\frac49\operatorname{diag}(1,1/4)\otimes I_2
\otimes\operatorname{diag}(4,1).
\end{aligned}
\tag{12}
\]

Keep their difference before combining the two boundary orders:

\[
\begin{aligned}
&-\frac12\left[\sqrt2c
\left\{[U_e,T][T,U_e^{-1}]-[U_b^{-1},T][T,U_b]\right\}
\right.\\
&\hspace{22mm}\left.
+\left\{[U_e,T][T,U_e^{-1}]-[U_b^{-1},T][T,U_b]\right\}
\sqrt2c^\dagger\right]\\
&=-\frac{\sqrt2}{2}\left[
\frac14 I_2\otimes\operatorname{diag}(1,1/9)
-\frac49\operatorname{diag}(1,1/4)\otimes I_2\right]
\otimes\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\end{aligned}
\tag{13}
\]

Place both (11) and (13) between exactly
`T^((t-2)/2)` and `T^((N-t-2)/2)`, with `t=N/3`. The squared
Hilbert--Schmidt norm of the completed column (11) is

\[
2\left(2^{t-2}+2^{N-t-2}\right)
(1+2^{-N})(1+3^{-N}).
\tag{14}
\]

The real Hilbert--Schmidt pairing of completed (13) against completed
(11) is

\[
\begin{aligned}
-\left(2^{t-2}+2^{N-t-2}\right)
\left[\frac14(1+2^{2-N})(1+3^{-N})
-\frac49(1+2^{-N})(1+3^{2-N})\right].
\end{aligned}
\tag{15}
\]

These follow by multiplying all eight diagonal transfer weights;
the two off-diagonal Fock entries receive the different powers
`2^((t-2)/2)` and `2^((N-t-2)/2)`. Thus both original arc lengths
occur in (14)--(15), and both coherent source entries are retained.
Only after the entire signed pairing is formed does their common
factor cancel. Its ratio to (14) is exactly

\[
\begin{aligned}
&-\frac18\frac{1+2^{2-N}}{1+2^{-N}}
+\frac29\frac{1+3^{2-N}}{1+3^{-N}}\\
&=\frac7{72}
-\frac38\frac{2^{-N}}{1+2^{-N}}
+\frac{16}{9}\frac{3^{-N}}{1+3^{-N}}\\
&>\frac7{72}-\frac3{8\,2^{36}}
>\frac7{144}\qquad (N\ge36).
\end{aligned}
\tag{16}
\]

The last strict inequality is equivalent to `54 < 7*2^36`.
All formulas include odd admitted periods: the half powers use
positive functional calculus, and their completed products yield
the exact integer exponents displayed above.

Equation (16) disproves only a proposed universal suppression from
long arcs, adjacent commutators and correctly ordered canonical rows
alone. It is not a counterexample for the original Wilson theory,
the complete source, or equation (10) of PR 221. It directs the next
estimate toward the joint physical force/source/magnetic cancellation,
or a proved transport to a completed full-current multiplier.

There is no beta-dependent Wilson convolution in this auxiliary
test, so (16) supplies no statement about `beta_N=4 log N`.

## 4. Verification and unresolved physical comparison

The companion checker has three exact finite algebra groups: the
sum-of-squares certificate (5), all eight-state density/source and
two-orientation identities (9)--(13), and the two-arc pairing
(14)--(16). It checks periods 36 and 39 directly, including the
noninteger half powers at period 39; a symbolic calculation checks
the closed ratio and its bound. The proof of the general identities
is the analytic calculation above. These checks do not integrate
the original gauge fields and do not assert a physical asymptotic
estimate.

The original combined signed force--magnetic--current residual of
[4, equation (10)] remains unbounded relative to the actual
`N^3 Z_N c_2(N/3)` at `beta_N=4 log N`. The Wilson bilinear force,
four-gluino term, source positions, both physical orientations, both
arcs and complete electric/magnetic interference remain in that
unresolved target. No scored leaf, numerator sign, admissible same-mass
tune or original limit is proved here. The reviewed score stays
`1011/25=40.44`; no ledger or acceptance file is changed.

## Sources

1. [Actual complete-current normalization](../../b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md),
   equations (16), (20), (23): the completed column and its actual cuts.
2. [Whole linked two-step transfer](../../b08_multibond_linked_20261129/transfer/whole_linked_two_step_transfer.md),
   equations (7a)--(7f): complete density/source placement and both orientations.
3. [Combined source contacts](../../b08_combined_current_20261129/transfer/combined_source_contacts.md),
   equations (5)--(9): the surviving ordered density contacts.
4. [Physical orbit covariance and residual](../../b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md),
   equations (9)--(10): the input whole signed force/current target.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/force_signed_comparison`.
