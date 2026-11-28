# Full original plaquette control from positive transfer and four-axis tilts

28 November 2026 UTC. Human operator: Li Botao. Authors: ChatGPT,
GPT-6 Astra Pro, `/root/collective_control_45` and `/root`.
Immutable scientific input: `015c166ec2a7d4a21ef26e006ceed4727db381cb`,
tree `565cc585c266bc62f23b5adbe92d8d154b983987`.

The coordinator `/root` supplied the arbitrary-period four-axis
positive-tilt and Schatten-Hölder argument in section 2. The author
`/root/collective_control_45` supplied the full hopping comparison,
the original signed-measure transfer, the complete source estimates,
and the explicit constants below. `/root/relative_tuning_45` is a
distinct internal AI reviewer; its review must be stored separately.

This is an actual finite-regulator theorem for every original period
`N>=3`. It does not assume positivity of a negative-mass background
Pfaffian. The resulting all-plaquette estimate holds at every fixed
positive mass, and on a specified small negative mass window, for a
fixed sufficiently small running-coupling coefficient. It proves
neither nonzero original Ward determinant nor a Ward numerator sign.

All seven imported files are byte-exact and pinned in
`source_registry.json`. Source labels below refer to those local files.

## 1. The exact auxiliary comparison retains the complete Majorana field

Keep the original Wilson action, full `12N^4`-coordinate Majorana
matrix, normalized Haar measure, oriented Berezin measure, all gauge
holonomies, and the original periodic spatial and antiperiodic
temporal spin signs [1]. For a single plaquette, write its existing
Wilson energy as `1-tr(U_p)/2`; it lies in `[0,2]`. The shifted
one-plaquette weight and coupling are exactly

\[
W_\beta(U_p)=\exp\{-\beta[1-\tfrac12\operatorname{tr}U_p]\},
\qquad \beta=4/g^2,
\qquad
S_W/g^2=\beta\sum_p[1-\tfrac12\operatorname{tr}U_p].
\tag{1}
\]

For an intermediate comparison only, give the same complete Majorana
field antiperiodic spin signs in all four directions. Gauge links
remain periodic. The original expectation is recovered explicitly
in sections 4 and 5; the comparison is not a changed physical
normalization.

The direct one-Majorana transfer proof [2, equations (4), (9), (10)]
continues to hold with real antiperiodic spatial seam signs. Its
spatial covariant shifts remain real unitary, its pairing matrix is
still antisymmetric, and its full canonical density is

\[
F_m^{\rm can}
=E\det B_m\,\Gamma(B_m^{-1})E^\dagger,
\quad
B_m=(1+m)I+\tfrac12\sum_{i=1}^3(T_i-I)^\dagger(T_i-I)>0,
\quad m>-1.
\tag{2}
\]

Here all symbols and all occupation degrees are those of [4,
equations (1)–(2)]. The two-spinor coherent coordinates retain all
four original Majorana spinor outputs and all `6N^3` complex Fock
modes; no state is removed. The exact Haar integration over temporal
holonomies gives the ordinary trace on the original physical Hilbert
space [3, equations (19)–(23)]. Antiperiodicity in the chosen time
direction is essential: no supertrace is substituted. With all four
spin signs antiperiodic, any coordinate axis may serve as time and
has this same positive trace construction. The cubic permutation of
coordinates carries the entire Clifford representation and the
oriented Majorana integral along with it. Its sign agrees at large
positive mass and hence, as a polynomial identity, throughout the
real mass interval.

Wilson convolution with the shifted weight (1) is positive for every
nonnegative coupling. At zero coupling its kernel is the constant
one and it is positive semidefinite. Every transfer used below is
positive trace class; strict positivity or an inverse of a tilted
transfer is never required.

The complete canonical mass comparison [4, equations (3)–(7)] uses
only the nonnegativity of the last term in `B_m`. It therefore applies
to these spatial seam signs without changing its normalization:

\[
Z_{m,\,\text{all antiperiodic}}
\ge(1+m)^{6N^4}Z_{\rm gauge}>0,
\qquad m>-1.
\tag{3}
\]

This assertion does not infer the sign of any individual background
Pfaffian. It uses every eigenvalue of the complete positive transfer
and the leading coefficient of the original full Pfaffian polynomial.

## 2. An exact four-axis moment inequality at every period

Fix one original plaquette in directions `mu,nu` and any
`0<=lambda<=beta`. Insert its full positive gauge function

\[
\exp\{\lambda[1-\tfrac12\operatorname{tr}U_p]\}.
\tag{4}
\]

In the shifted convention (1), the affected weight becomes exactly

\[
W_\beta(U_p)
\exp\{\lambda[1-\tfrac12\operatorname{tr}U_p]\}
=W_{\beta-\lambda}(U_p).
\tag{5}
\]

If an unshifted weight `exp(beta tr(U_p)/2)` is used instead, the
right side has an additional factor `exp(+lambda)`. Equation (5)
keeps that normalization automatically at every dissemination step.

First regard `mu` as time. The insertion changes one spatial-bond
convolution in one time step from coupling `beta` to
`beta-lambda`. Its kernel is still positive, so the resulting
complete one-step transfer is positive. For the original transfer
`T` and this one-step transfer `T_tilt`, Schatten Hölder gives

\[
\begin{aligned}
0&\le
\frac{\operatorname{Tr}(T^{N-1}T_{\rm tilt})}
     {\operatorname{Tr}T^N}\\
&\le
\left[
\frac{\operatorname{Tr}T_{\rm tilt}^{N}}
     {\operatorname{Tr}T^N}
\right]^{1/N}.
\end{aligned}
\tag{6}
\]

The numerator on the right is the original full integral with all
`N` translates of that plaquette in the `mu` direction tilted. No
fermion coefficient or state has been removed.

Now regard `nu` as time. The tilted column consists of `N` positive
bond-convolution changes in a single `nu` time step. The product
kernel is positive, and (6) disseminates that entire column through
`nu`. This gives the complete `mu,nu` plane and a further exponent
`1/N`.

For either remaining axis, the already tilted plaquettes are all
spatial and lie in one time slice. Their combined insertion is a
positive scalar multiplication operator `f` on the complete slice
space. The exact trace with one insertion is

\[
\begin{aligned}
\operatorname{Tr}(fT^N)
&=\operatorname{Tr}
 [(T^{1/2}fT^{1/2})T^{N-1}],\\
\operatorname{Tr}(T^{1/2}fT^{1/2})^N
&=\operatorname{Tr}(f^{1/2}Tf^{1/2})^N.
\end{aligned}
\tag{7}
\]

Both operators in the second line are positive. The scalar `f`
commutes with the slice density, so the last trace is exactly the
full integral with this spatial gauge tilt on every slice. Applying
(6) through (7) first to the third axis and then the fourth produces
all `N^4` plaquettes of that orientation. The four Hölder exponents
multiply to `1/N^4`.

Let the denominator in the following formula retain the unmodified
all-antiperiodic integral; the numerator changes only the displayed
one orientation of gauge couplings. The resulting exact inequality is

\[
\boxed{
0\le
\left\langle
e^{\lambda[1-\operatorname{tr}U_p/2]}
\right\rangle_{m,\,\text{all antiperiodic}}
\le
\left[
\frac{Z_{m,\,\text{all antiperiodic};\,
\beta\text{ replaced by }\beta-\lambda
\text{ on the full }\mu\nu\text{ orientation}}}
 {Z_{m,\,\text{all antiperiodic}}}
\right]^{1/N^4}.}
\tag{8}
\]

Every positive integer length in the trace proof is allowed; we use
`N>=3` to retain the original distinct-link Wilson convention. There
is no even-period, dyadic-period, or block-tiling hypothesis. This
proof does not replace a plaquette indicator by a convolution kernel
of an unproved sign.

## 3. Explicit volume-independent moment cost

For real `m>-1`, the complete Wilson matrix obeys
`||D_W(m)||<=m+8`, so the modulus of every full vacuum Pfaffian is at
most `(m+8)^(6N^4)` [4, equations (9)–(10)]. At `lambda=beta` the
remaining five plaquette orientations have weights at most one.
Consequently the numerator of (8) is at most `(m+8)^(6N^4)`.

Use the exact all-link cube about the identity from [6, section 3],
with the stereographic coordinate radius `min(1,g/24)` on each of the
`4N^4` original links. Its full normalized Haar measure is at least
`[min(1,g/24)^3/(2 pi^2)]^(4N^4)`. Since the identity configuration
is a true global action minimum, the inherited joint second-derivative
bound gives `S_W<=4N^4 g^2` on this cube. Therefore

\[
Z_{\rm gauge}\ge
e^{-4N^4}
\left[\frac{\min(1,g/24)^3}{2\pi^2}\right]^{4N^4}.
\tag{9}
\]

This intentionally uses the already proved stereographic radius and
its safe action constant; it does not identify it with a smaller
chord radius. Combining (3), (8), and (9) proves

\[
\boxed{
0\le
\left\langle
e^{(4/g^2)[1-\operatorname{tr}U_p/2]}
\right\rangle_{m,\,\text{all antiperiodic}}
\le
\left(\frac{m+8}{m+1}\right)^6
e^4
\left[2\pi^2\max(1,24/g)^3\right]^4.}
\tag{10}
\]

Equation (10) is a signed-integral identity and bound when the mass is
negative. It does not by itself assert positivity of the full joint
spacetime gauge measure.

There is nevertheless a positive **single-plaquette marginal** in
this all-antiperiodic comparison, for every mass greater than minus
one. Choose either axis transverse to that plaquette as time.
Every bounded nonnegative function of this plaquette is then a
positive scalar multiplication on one complete spatial slice. Its
exact expectation is

\[
\left\langle f(U_p)\right\rangle_{m,\,\text{all antiperiodic}}
=
\frac{\operatorname{Tr}(fT^N)}{\operatorname{Tr}T^N}
=
\frac{\operatorname{Tr}(f^{1/2}T^Nf^{1/2})}
     {\operatorname{Tr}T^N}\ge0,\qquad f\ge0.
\tag{10a}
\]

Thus ordinary one-variable Markov inequality applies to this
marginal even at signed mass. This proves no positivity of the
full spacetime gauge marginal, or of a joint event using many time
slices. The transverse-slice observation was supplied by the
coordinator and independently confirmed by the distinct reviewer.

## 4. Original spin structure at a fixed positive mass

For any spin signs and any original gauge field, the four complete
directional hopping combinations

\[
\frac{1-\gamma_\mu}{2}T_\mu
+\frac{1+\gamma_\mu}{2}T_\mu^\dagger
\tag{11}
\]

are unitary. This follows from `gamma_mu^2=I`, the orthogonality of
the two complementary spin factors, and their commutation with the
full color-site shift. Their sum has norm at most four. For `m>0`
the full oriented Pfaffian is strictly positive, and its exact
convergent logarithm is

\[
\begin{aligned}
\log\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}
={}&6N^4\log(m+4)\\
&-\frac12\sum_{k=1}^{\infty}
\frac{
\operatorname{Tr}
\left\{\sum_{\mu=0}^3
\left[\frac{1-\gamma_\mu}{2}T_\mu
+\frac{1+\gamma_\mu}{2}T_\mu^\dagger\right]\right\}^k}
{k(m+4)^k}.
\end{aligned}
\tag{12}
\]

Every trace retains all `12N^4` coordinates. A closed nearest-neighbor
walk of length less than `N` has zero winding in every direction, so
its product of seam signs is one. Thus changing the three spatial
spin signs leaves all terms with `k<N` in (12) exactly unchanged.
For each remaining `k`, the difference of the two full traces is at
most `24N^4 4^k`. Hence

\[
\begin{aligned}
\left|\log
\frac{
\operatorname{Pf}(CD_W(m))_{\rm original}/\operatorname{Pf}C}
{
\operatorname{Pf}(CD_W(m))_{\rm all\ antiperiodic}/\operatorname{Pf}C}
\right|
&\le12N^4\sum_{k=N}^{\infty}
\frac1k\left(\frac4{m+4}\right)^k\\
&\le\frac{12N^3(m+4)}m
\left(\frac4{m+4}\right)^N.
\end{aligned}
\tag{13}
\]

Both laws are positive here. Their normalized probabilities therefore
differ by at most the exponential of twice the last bound in (13).

For SU(2), the original fundamental operator norm satisfies exactly

\[
1-\tfrac12\operatorname{tr}U_p
=\tfrac12\|I-U_p\|^2,
\qquad
2(2-\operatorname{tr}U_p)=2\|I-U_p\|^2.
\tag{14}
\]

The existing fundamental smooth-plaquette threshold [7] is
`1/311040`. Applying ordinary Markov inequality to (10), then (13),
and finally the union over all `6N^4` original plaquettes proves

\[
\boxed{
\begin{aligned}
&\frac1{Z_m}
\int_{\max_p\|I-U_p\|>1/311040}
e^{-S_W/g^2}
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}\,dU\\
&\quad\le
6N^4
\exp\left\{\frac{24N^3(m+4)}m
\left(\frac4{m+4}\right)^N\right\}
\left(\frac{m+8}{m+1}\right)^6e^4
\left[2\pi^2\max(1,24/g)^3\right]^4
\exp\left\{-\frac1{48372940800g^2}\right\},
\quad m>0.
\end{aligned}}
\tag{15}
\]

The physical partition in (15) has the original spatial and temporal
spin signs. It has not been replaced by the comparison partition.
For every fixed `m>0` the spin-sign error tends to zero exponentially
in `N`.

## 5. A signed original theorem on a small negative mass window

Use precisely the original common-spin event and quantities from
[5, sections 4–5]:

\[
u=\frac{g^2}{146279772979200},\qquad
\eta=N^4\exp\left[-\frac1{1016064u^2}\right],
\qquad b=m+u.
\tag{16}
\]

Assume

\[
0<g\le1,\quad N>2\lceil u^{-1/2}\rceil+2,\quad
\eta\le\tfrac14,\quad
-\frac u2\le m\le\frac1{2592}.
\tag{17}
\]

The inherited common event `G` guarantees
`Re D_W(0)>u` for all sixteen spin signs. Under each absolute vacuum
law, and separately under each nonzero absolute coordinate-source
law, its complement has probability at most `eta`. On `G`, each
full vacuum Pfaffian has positive orientation and
`||D_W(m)^{-1}||<=1/b`, with `b>=u/2`.

The source-law assertion combines both parts of the imported proof:
section 4 proves the same degree-four conditional rare-box estimate
separately for every complete coordinate minor, and section 5 makes
the local-box event independent of all sixteen seam signs. The
conditional iteration and translated-box union from section 4
therefore apply to that same common event under each minor's
absolute law. This does not infer a source-law bound from the vacuum
probability alone.

The full trace of the Chebyshev logarithm in [5, equation (11)] gives
the common-spin bound

\[
E_N\le\frac{384N^3}{b}e^{-Nb/16}.
\tag{18}
\]

The two complete positive Pfaffians on `G` differ by a factor in
`[exp(-E_N),exp(E_N)]`. All negative signs, singular strata and
source coefficients on its complement are retained in the inherited
absolute probability estimate. In particular the original and the
all-antiperiodic signed normalizations each obey

\[
Z_m\ge(1-2\eta)Z_{\rm abs},\qquad
\frac{Z_{{\rm abs},\,\text{all antiperiodic}}}
     {Z_{{\rm abs},\,\text{original}}}
\le\frac{e^{E_N}}{1-\eta}.
\tag{19}
\]

For completeness, the second inequality follows by integrating the
positive comparison only on `G`: its all-antiperiodic integral is at
least `(1-eta)` times the all-antiperiodic absolute normalization,
and at most `exp(E_N)` times the original absolute normalization.

For one plaquette, (10a) applies ordinary Markov inequality to the
complete all-antiperiodic single-plaquette marginal. Removing its
bad-event part then costs at most eta times the corresponding full
absolute normalization. Explicitly,

\[
\begin{aligned}
&\int_{G\cap\{\|I-U_p\|>1/311040\}}e^{-S_W/g^2}
\frac{\operatorname{Pf}(CD_W(m))_{\rm all\ antiperiodic}}
     {\operatorname{Pf}C}\,dU\\
&\quad\le
e^{-\lambda/(2\cdot311040^2)}
Z_{m,\,\text{all antiperiodic}}
\left\langle e^{\lambda[1-\operatorname{tr}U_p/2]}
\right\rangle_{m,\,\text{all antiperiodic}}
+\eta Z_{{\rm abs},\,\text{all antiperiodic}}.
\end{aligned}
\tag{20}
\]

Equation (20) retains the possible negative contribution of the
single-plaquette indicator outside G. It uses positivity only of the
proved marginal (10a). Use (10), (19), and `lambda=beta=4/g^2`. Sum over all
`6N^4` rough-plaquette events only inside `G`, then add the original
absolute contribution of `G^c` once. The resulting physical bound is

\[
\boxed{
\begin{aligned}
&\frac1{Z_m}
\int_{\max_p\|I-U_p\|>1/311040}
e^{-S_W/g^2}
\left|\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}\right|\,dU\\
&\le
\frac{6N^4e^{2E_N}}{(1-2\eta)(1-\eta)}
\left[
e^{-1/(48372940800g^2)}
\left(\frac{m+8}{m+1}\right)^6e^4
\left(2\pi^2\max(1,24/g)^3\right)^4
+\eta
\right]
+\frac{\eta}{1-2\eta}.
\end{aligned}}
\tag{21}
\]

The left side is absolute rough-field contribution divided by the
original signed physical partition. It is stronger than an estimate
on a separately normalized auxiliary source law. Its denominator is
strictly positive by the original thermal theorem and (19).

## 6. Every original source coefficient remains

Use the complete raw source coefficients `P_(m,I)` and original
coordinate order of [6, equations (2)–(3)], with `|I|=2k` and
`0<=k<=6N^4`. On `G`, the exact full inverse formula and the
Pfaffian comass bound give

\[
|P_{m,I}(U)|\le b^{-k}
\frac{\operatorname{Pf}(CD_W(m;U))}{\operatorname{Pf}C}.
\tag{22}
\]

This is an identity and bound for the insertion coefficient of the
full original Berezin integral, including complete saturation. No
physical operator or field domain is restricted. Odd coefficients
remain present as exactly zero coefficients.

The inherited `eta` bound under the absolute law of this very
coefficient implies

\[
\int e^{-S_W/g^2}|P_{m,I}|\,dU
\le\frac{b^{-k}}{1-\eta}Z_{{\rm abs},\,\text{original}}.
\tag{23}
\]

Let `P_abs,original` below mean normalization by the full original
absolute vacuum integral, solely inside the right-hand estimate.
Splitting only the estimate into `G` and `G^c`, (22)–(23) give

\[
\boxed{
\begin{aligned}
&\frac1{Z_m}
\int_{\max_p\|I-U_p\|>1/311040}
e^{-S_W/g^2}|P_{m,I}(U)|\,dU\\
&\quad\le\frac{b^{-k}}{1-2\eta}
\left[
P_{{\rm abs},\,\text{original}}
\left(\max_p\|I-U_p\|>\frac1{311040}\right)
+\frac\eta{1-\eta}
\right].
\end{aligned}}
\tag{24}
\]

An explicit bound for the probability in (24) is exactly the right
side of (21) multiplied by `(1-2 eta)`; it is obtained before the
last physical-normalization step of its proof. Thus (24) contains
no unproved probability supplier.

Every original gauge-dependent linear source is recovered by its
full exterior expansion in these coordinate coefficients. For rows
`F_1,...,F_(2k)` the expansion coefficients are the determinants of
their complete `2k`-column submatrices. Keeping every such determinant
and multiplying its absolute supremum by (24) bounds the corresponding
full current or source coefficient. The gauge-dependent clovers and
their actual coefficients are not replaced. Alternatively, on `G`
the full-row bound is `b^(-k) product_j ||F_j||_2` times the positive
vacuum Pfaffian; on `G^c` the same complete exterior sum applies.

The complete norm of all `2^(12N^4)` raw-coordinate source slots,
at the prescribed weight `t>=0` of [6, equation (2)], satisfies the
following explicit, possibly large consequence of (24):

\[
\begin{aligned}
&\frac1{Z_m}\int_{\max_p\|I-U_p\|>1/311040}
e^{-S_W/g^2}\|P_m(U)\|_t\,dU\\
&\le
\frac{
P_{{\rm abs},\,\text{original}}
(\max_p\|I-U_p\|>1/311040)+\eta/(1-\eta)}{1-2\eta}
\sum_{k=0}^{6N^4}\binom{12N^4}{2k}\left(\frac tb\right)^k\\
&=
\frac{
P_{{\rm abs},\,\text{original}}
(\max_p\|I-U_p\|>1/311040)+\eta/(1-\eta)}{1-2\eta}
\frac{
(1+\sqrt{t/b})^{12N^4}+(1-\sqrt{t/b})^{12N^4}}2.
\end{aligned}
\tag{25}
\]

The first inequality uses the full weighted coefficient one-norm to
bound the existing full weighted Euclidean norm. Every coefficient
and every physical source weight is retained. Formula (25) does not
assert uniform smallness after summing an exponentially growing
family at a fixed nonzero source weight. Fixed-degree coefficients
have the stronger direct bound (24).

## 7. The exact simultaneous running-coupling consequence and its limits

Take the original periods with `3|N`, without any further divisibility
restriction, and

\[
g_N^2=\frac{K_0}{\log N},\qquad
0<K_0<\frac1{193491763200}.
\tag{26}
\]

At every fixed positive mass in the original cap, (15) tends to zero.
For every mass sequence in the explicitly signed window

\[
-\frac{K_0}{292559545958400\log N}
\le m_N\le\frac1{2592},
\tag{27}
\]

the hypotheses (17) hold for all sufficiently large `N`.
Indeed `b>=u/2`, and (16), (18) give the explicit bounds

\[
\begin{aligned}
\eta&=
\exp\left[
4\log N-
\frac{146279772979200^2}{1016064K_0^2}(\log N)^2
\right],\\
E_N&\le
\frac{768\cdot146279772979200}{K_0}
N^3\log N\,
\exp\left[
-\frac{K_0N}{32\cdot146279772979200\log N}
\right].
\end{aligned}
\tag{28}
\]

Both displayed errors tend to zero faster than every fixed inverse
power of `N`. The elementary ratio in (21) is bounded
throughout the original cap by `(20735/2591)^6`, because
`(m+8)/(m+1)` is decreasing for `m>-1`. Its main running factor is
exactly

\[
\begin{aligned}
&6\left(\frac{20735}{2591}\right)^6e^4
(2\pi^2)^4 24^{12}K_0^{-6}
(\log N)^6
N^{\,4-1/(48372940800K_0)},\\
&4-\frac1{48372940800K_0}<0
\quad\Longleftrightarrow\quad
K_0<\frac1{193491763200}.
\end{aligned}
\tag{29}
\]

Thus the entire left side of (21) tends to zero on (26)–(27). Every
fixed-degree raw source coefficient in (24) also tends to zero, since
`b^(-k)<=(292559545958400 log N/K_0)^k` only contributes a fixed
power of `log N`. A family of source rows whose explicit exterior
coefficient bound grows as a fixed power of `N` requires the
correspondingly stronger inequality on the exponent in (29); no
such extra factor is silently ignored.

The constant in (26) is a sufficient coefficient for this specific
very small plaquette threshold. This theorem does not claim the same
smooth-plaquette event becomes probable at `K_0=1`. The negative
window (27) does not include the fixed negative endpoint as `N`
increases and does not locate the interacting critical bare mass.

The fundamental threshold also gives
`||I-Ad U_p||<=2||I-U_p||<=1/155520` on its complement, the
previously specified sufficient smooth-field condition for the full
inverse bound at the fixed negative endpoint `m=-1/2592` [7]. The
new small negative window does not reach that endpoint as the period
increases; no endpoint inverse bound is inferred at all the masses
in (27). Source estimates (22)–(25) use the separate gap `b=m+u`
on the common event. This is
plaquette smoothness; it is not the separate Ward admissibility
condition `delta_N!=0`. In particular none of (8)–(29) establishes
an original integrated numerator sign or the required scaled Ward
mass limit. No score, criterion, weight, or prior credit is changed.

## Sources and verification scope

1. `sources/current_and_ward.md`: original action, full Wilson operator,
   spin structure, four-leaf clovers, sources, and Ward normalization.
2. `sources/all_slab_majorana_transfer.md`: direct full one-Majorana
   positive Fock density and Wilson convolution.
3. `sources/source_transfer_theorem.md`: exact thermal trace,
   retained gauge holonomies, and all source insertions.
4. `sources/wilson_mass_normalization.md`: full mass comparison,
   partition lower bound, and complete Pfaffian comass bound.
5. `sources/compact_ward_root.md`: common all-spin event, each absolute
   coordinate-source tail, full Chebyshev trace, and signed normalization.
6. `sources/complete_source_block_improvement.md`: complete source
   coefficient convention, full source determinant, and joint-link cube.
7. `sources/conditional_energy_tails.md`: the original smooth
   fundamental and adjoint plaquette thresholds and the exact
   negative-endpoint inverse scope.

`verify_full_original_plaquette_control.py` checks the exact Clifford
and full-color hopping algebra, closed-walk spin seams including the
first winding terms, every plaquette orientation in all four tilt
steps at odd and even periods, the shifted Wilson scalar convention,
noncommuting positive-transfer Hölder checks including a singular
zero-coupling kernel, source normalization algebra, and exact running
constants. The analytic proofs above address arbitrary original
gauge fields and periods. No full physical gauge integral is executed
by these finite checks.
