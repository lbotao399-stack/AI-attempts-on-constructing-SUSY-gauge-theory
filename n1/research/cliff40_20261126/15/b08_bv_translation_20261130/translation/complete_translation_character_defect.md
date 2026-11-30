# Complete translation characters of the zero-mass paired insertion

30 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/translation_defect`.
Input PR 239: `ad7f44f74b498d4f825d7c48bc909ede3d567cd9`;
tree `406608ae57689d37212ab279fb86d2860363c2db`.
Issue 149, task cliff40-15, independent Wilson–Majorana BV/QME line.

**Result.** Translation characters remove a sink/probe pair with
unequal opposite momenta. They remove none of the four complete
electric–magnetic products in the original paired insertion defect.
The original and even-period staggered bilocals both have total
translation character zero. The full mass reflection also changes
every inserted Wilson polynomial to the Wilson polynomial minus
sixteen times the original scalar insertion. Both resulting finite
binomial sums and all contacts must remain. The pure electric terms
cancel only after exchanging both retained insertion degrees across
the complete double sum. The surviving signed center integral has
coefficient minus one-quarter before ordering its two slab sums.
No physical anchor or one-sided moment dominance is evaluated here.

This is one joined exact translation/reflection/paired-insertion
calculation, with zero diagnostic groups and zero completion credit.
It does not repeat the inherited symmetric enclosing calculation.
Reviewed value remains `1011/25 = 40.44`; target `809/20 = 40.45`
is not established.

## 1. Full source Fourier sums and their exact translation law

Retain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N.
\tag{1}
\]

Every hat means the original complete oriented Berezin and
Wilson-weighted Haar integral. A gauge argument on a hat means
only the complete Berezin source polynomial before that Haar
integration. The original readouts remain
\(\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G)\) and
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\).
The complete source spinors, charge-conjugation matrix and Wilson
operator retain the [original definitions][ward].

A spatial momentum argument below means exactly the Fourier sum
of the indicated original field. Every momentum is retained in
the decomposition, with
\(\vec p=2\pi(n_1,n_2,n_3)/N\),
\(n_1,n_2,n_3\in\{0,1,\ldots,N-1\}\). Explicitly,

\[
\begin{aligned}
\chi_0(\vec q)
 &=\sum_{\vec y}e^{-i\vec q\cdot\vec y}\chi(0,\vec y),\\
\chi_t(\vec p)
 &=\sum_{\vec x}e^{-i\vec p\cdot\vec x}\chi(t,\vec x),\\
(\partial_0^cS_0)_t(\vec p)
 &=\frac12\sum_{\vec x}e^{-i\vec p\cdot\vec x}
 [S_0(t+1,\vec x)-S_0(t-1,\vec x)],\\
(\partial_0^cT_0)_t(\vec p)
 &=\frac12\sum_{\vec x}e^{-i\vec p\cdot\vec x}
 [T_0(t+1,\vec x)-T_0(t-1,\vec x)].
\end{aligned}
\tag{2}
\]

The notation \(\chi(0)\) without a momentum argument remains
the complete probe at the spacetime origin. Its exact inversion is

\[
\chi(0)=\frac1{N^3}\sum_{\vec q}\chi_0(\vec q).
\tag{3}
\]

No spinor position or curvature plane has been expanded or removed.
The electric and magnetic parts of the sink use the same full sums
in (2), and retain the full probe in (3).

A common spatial displacement by \(\vec z\) of every gauge
link and Majorana coordinate preserves the original Haar measure,
oriented Berezin measure, Wilson action and temporal seam. It sends
each Fourier source with momentum \(\vec p\) to itself times
\(e^{i\vec p\cdot\vec z}\). The entire inserted polynomial
\(\lambda^TCW\lambda\) is invariant: the complete Wilson
matrix and both Majorana factors are translated together, with the
site sums relabeled. Every power has the same total character zero.
The original scalar insertion
\(\Sigma=\tfrac12\lambda^TC\lambda\) is invariant as well.

Thus for every insertion degree and each original readout,

\[
\begin{aligned}
&\widehat{\ell_i\big((\partial_0^cS_0)_t(\vec p)
 \chi_0(\vec q)^T\big)(\lambda^TCW\lambda)^k}\\
&\quad=e^{i(\vec p+\vec q)\cdot\vec z}
\widehat{\ell_i\big((\partial_0^cS_0)_t(\vec p)
 \chi_0(\vec q)^T\big)(\lambda^TCW\lambda)^k},\\
&\widehat{\ell_i\big((\partial_0^cT_0)_t(\vec p)
 \chi_0(\vec q)^T\big)(\lambda^TCW\lambda)^k}\\
&\quad=e^{i(\vec p+\vec q)\cdot\vec z}
\widehat{\ell_i\big((\partial_0^cT_0)_t(\vec p)
 \chi_0(\vec q)^T\big)(\lambda^TCW\lambda)^k},
\qquad i=1,2.
\end{aligned}
\tag{4}
\]

Average (4) over all spatial displacements. The exact finite
character identity is

\[
\frac1{N^3}\sum_{\vec z}e^{i(\vec p+\vec q)\cdot\vec z}
=\prod_{j=1}^3
\left[\frac1N\sum_{z_j=0}^{N-1}e^{i(p_j+q_j)z_j}\right]
=\begin{cases}
1,&\vec p+\vec q=0\pmod{2\pi},\\
0,&\vec p+\vec q\ne0\pmod{2\pi}.
\end{cases}
\tag{5}
\]

For a nontrivial character, the one-dimensional sum is zero by
the finite geometric series; for the trivial character it is N.
This proves (5) for every period, without assigning a spectrum or
using any estimate. The same proof applies to the full current
and both electric/magnetic sink parts. Both original readout
matrices commute with the scalar translation factor, so a gamma-zero
readout obeys the identical spatial selection rule.

## 2. The original and staggered bilocals both survive

Combining (3)–(5), the complete original zero-momentum amplitudes
with their full insertion are exactly

\[
\begin{aligned}
&\widehat{\ell_i((\partial_0^cS_0)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}\\
&\quad=\frac1{N^3}
\widehat{\ell_i\big((\partial_0^cS_0)_t(\vec0)
 \chi_0(\vec0)^T\big)(\lambda^TCW\lambda)^k},\\
&\widehat{\ell_i((\partial_0^cT_0)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}\\
&\quad=\frac1{N^3}
\widehat{\ell_i\big((\partial_0^cT_0)_t(\vec0)
 \chi_0(\vec0)^T\big)(\lambda^TCW\lambda)^k}.
\end{aligned}
\tag{6}
\]

For even N, the alternating spatial coefficient is the allowed
character at \((\pi,\pi,\pi)\), which equals its own negative
modulo \(2\pi\). The distinct staggered source amplitudes are

\[
\begin{aligned}
&\widehat{\ell_i\left(
 \sum_{\vec x}(-1)^{x_1+x_2+x_3}
 (\partial_0^cS_0)(t,\vec x)\chi(0)^T\right)
 (\lambda^TCW\lambda)^k}\\
&\quad=\frac1{N^3}
\widehat{\ell_i\big((\partial_0^cS_0)_t(\pi,\pi,\pi)
 \chi_0(\pi,\pi,\pi)^T\big)(\lambda^TCW\lambda)^k},\\
&\widehat{\ell_i\left(
 \sum_{\vec x}(-1)^{x_1+x_2+x_3}
 (\partial_0^cT_0)(t,\vec x)\chi(0)^T\right)
 (\lambda^TCW\lambda)^k}\\
&\quad=\frac1{N^3}
\widehat{\ell_i\big((\partial_0^cT_0)_t(\pi,\pi,\pi)
 \chi_0(\pi,\pi,\pi)^T\big)(\lambda^TCW\lambda)^k}.
\end{aligned}
\tag{7}
\]

The selection factor is one for (6) and one for (7). The nonzero
relative momentum in (7) does not give a nonzero total character.
Both complete bilocals are invariant. Their different values have
not been identified. Neither original c2 nor the actual denominator
is replaced by the staggered current.

There is an exact mixed-character zero: a sink at \(\vec0\)
paired with a probe at \((\pi,\pi,\pi)\), or the reverse,
vanishes in either line of (4). Those are off-diagonal bilocals.
They are absent from both complete physical amplitudes (6) and
(7). Setting them to zero therefore removes no term of the original
paired defect. In particular an electric–magnetic cross product
is not such a mixed-character bilocal: electric and magnetic sinks
at the same source momentum have the same translation character.

The two original histories can be translated independently. Their
selection factors are the product of two copies of (5), so the
conditions are separately

\[
\vec p_1+\vec q_1=0\pmod{2\pi},\qquad
\vec p_2+\vec q_2=0\pmod{2\pi}.
\tag{8}
\]

It is insufficient to require only that all four momenta sum to
zero across histories. Every actual original or staggered bilocal
already meets its own condition, so its product with either neutral
bilocal in the other history is allowed. No translation character
signs its value.

In a transfer representation, the original source momentum zero
permits every equal-momentum state pair; it does not force either
state momentum to zero. The staggered mark instead transfers
\((\pi,\pi,\pi)\). All allowed states and degeneracies in
both thermal arcs remain. No zero of a source matrix element is
used to remove a physical state sector.

## 3. The odd-period alternating source has all periodic characters

For odd N, the alternating coefficient on a chosen fundamental
spatial cell is not a character of the original periodic translation
group. Its exact expansion in all original periodic characters is

\[
(-1)^{x_1+x_2+x_3}
=\frac8{N^3}\sum_{\vec p}
\frac{e^{-i\vec p\cdot\vec x}}
 {(1+e^{ip_1})(1+e^{ip_2})(1+e^{ip_3})}.
\tag{9}
\]

Indeed, in each direction,

\[
\frac1N\sum_{x=0}^{N-1}(-1)^xe^{ipx}
=\frac{1-(-e^{ip})^N}{N(1+e^{ip})}
=\frac2{N(1+e^{ip})}.
\tag{10}
\]

None of the denominators vanishes for odd N, and every coefficient
in (9) is nonzero. Substitution in the complete weighted sink sum
therefore retains all \(N^3\) original momentum arguments, with
the complete opposite-momentum probe for each one through (3)–(5).
For example its complete S0 amplitude equals

\[
\begin{aligned}
&\widehat{\ell_i\left(
 \sum_{\vec x}(-1)^{x_1+x_2+x_3}
 (\partial_0^cS_0)(t,\vec x)\chi(0)^T\right)
 (\lambda^TCW\lambda)^k}\\
&\quad=\frac8{N^6}\sum_{\vec p}
\frac{
 \widehat{\ell_i\big((\partial_0^cS_0)_t(\vec p)
 \chi_0(-\vec p)^T\big)(\lambda^TCW\lambda)^k}}
 {(1+e^{ip_1})(1+e^{ip_2})(1+e^{ip_3})}.
\end{aligned}
\tag{11}
\]

The identical formula with S0 replaced by T0 retains both complete
electric boundary pieces. The coefficient pairs at opposite momenta
are complex conjugates; the complete original real integral is
not replaced by an individually real momentum contribution.

Equations (9)–(11) are an exact reexpression of a weighted source
in the original periodic-spatial theory. They do not repair the
spin-structure change of actual mass staggering at odd N. That
change relates spatially periodic to spatially antiperiodic fermions
and temporal antiperiodic to periodic fermions. It is not a second
mass of the original odd-period physical law. Consequently an
even-period character argument cannot discard any required odd
member of the original three-divisible family.

## 4. The full reflected insertion, not only the reflected source

For even N, the [original mass reflection][staggered] uses
\(\lambda(x)\mapsto i(-1)^{x_0+x_1+x_2+x_3}\lambda(x)\).
Conjugating each full directional shift by the alternating sign
reverses it. Hence the Wilson difference is carried to \(8-W\).
The two factors of i in the inserted quadratic polynomial give
the exact full-field identity

\[
\begin{aligned}
\lambda^TCW\lambda
&\longmapsto
-\lambda^TC(8-W)\lambda\\
&=\lambda^TCW\lambda-8\lambda^TC\lambda
=\lambda^TCW\lambda-16\Sigma.
\end{aligned}
\tag{12}
\]

This field substitution differs from the selected fundamental
link-center involution, which leaves the entire adjoint Wilson
matrix and its insertion unchanged. Confusing those operations
would remove a complete scalar insertion.

Both quadratic insertions are even Grassmann polynomials and
commute. Therefore the complete transformed powers in the two
independent histories are, separately,

\[
\begin{aligned}
(\lambda^TCW\lambda-16\Sigma)^k
 &=\sum_{j=0}^k\binom{k}{j}
 (-16)^{k-j}(\lambda^TCW\lambda)^j\Sigma^{k-j},\\
(\lambda^TCW\lambda-16\Sigma)^l
 &=\sum_{h=0}^l\binom{l}{h}
 (-16)^{l-h}(\lambda^TCW\lambda)^h\Sigma^{l-h}.
\end{aligned}
\tag{13}
\]

The first and second lines act in different Berezin integrals.
Their product retains every pair \(j,h\), every coefficient
\((-16)^{k+l-j-h}\binom{k}{j}\binom{l}{h}\), and the
original factors \(1/(k!l!)\). Every term is still translation
neutral. Translation invariance gives no cancellation between
their different scalar/Wilson insertion degrees.

The same substitution sends \(\Sigma\) to \(-\Sigma\).
Applying it twice therefore returns the full Wilson insertion:
\((\lambda^TCW\lambda-16\Sigma)-16(-\Sigma)
=\lambda^TCW\lambda\). This consistency identity removes
neither scalar term from a single reflection.

The full centered sink acquires \(-i(-1)^t\), while the probe
acquires i. Thus each inserted S0 or T0 readout obtains the common
factor \((-1)^t\), and its source/probe momenta both shift by
\((\pi,\pi,\pi)\). Their sum remains zero modulo \(2\pi\).
For example the exact complete identity at zero mass is

\[
\begin{aligned}
&\widehat{\ell_i\big((\partial_0^cS_0)_t(\vec0)
 \chi_0(\vec0)^T\big)(\lambda^TCW\lambda)^k}(0)\\
&\quad=(-1)^t\sum_{j=0}^k\binom{k}{j}(-16)^{k-j}
\widehat{\ell_i\big((\partial_0^cS_0)_t(\pi,\pi,\pi)
 \chi_0(\pi,\pi,\pi)^T\big)
 (\lambda^TCW\lambda)^j\Sigma^{k-j}}(-8),\\
&\widehat{\ell_i\big((\partial_0^cT_0)_t(\vec0)
 \chi_0(\vec0)^T\big)(\lambda^TCW\lambda)^l}(0)\\
&\quad=(-1)^t\sum_{h=0}^l\binom{l}{h}(-16)^{l-h}
\widehat{\ell_i\big((\partial_0^cT_0)_t(\pi,\pi,\pi)
 \chi_0(\pi,\pi,\pi)^T\big)
 (\lambda^TCW\lambda)^h\Sigma^{l-h}}(-8).
\end{aligned}
\tag{14}
\]

The two response factors multiply to one in each numerator product.
Both gamma-zero and ordinary readouts remain. The normalized
divisor transforms into the complete staggered current at mass
minus eight, not the ordinary current there. In particular,

\[
Z_N(0)c_2(0)
=-\frac{(-1)^t}{N^3}
\widehat{\ell_2\big(\chi_t(\pi,\pi,\pi)
 \chi_0(\pi,\pi,\pi)^T\big)}(-8).
\tag{15}
\]

The squared divisor in (15) equals the original one by this exact
change of variables, but it is outside the admitted mass cap and
has the changed spatial source. No original-source anchor inside
the cap follows from (14)–(15).

## 5. The paired defect after the complete character resolution

Apply (6) to the [exact mass-zero defect][anchor], equation (11).
No insertion degree is removed. The original physical numerator is

\[
\boxed{\begin{aligned}
\frac{P(0)}{[Z_N(0)c_2(0)]^2}
={}&-\frac1{2N^6[Z_N(0)c_2(0)]^2}
\sum_{\substack{0\le k,l\le6N^4-1\\k+l\ge1}}
\frac1{k!l!}\Bigg\{\\
&\widehat{\ell_2\big((\partial_0^cS_0)_t(\vec0)
 \chi_0(\vec0)^T\big)(\lambda^TCW\lambda)^k}(0)
\widehat{\ell_1\big((\partial_0^cT_0)_t(\vec0)
 \chi_0(\vec0)^T\big)(\lambda^TCW\lambda)^l}(0)\\
&-\widehat{\ell_1\big((\partial_0^cS_0)_t(\vec0)
 \chi_0(\vec0)^T\big)(\lambda^TCW\lambda)^k}(0)
\widehat{\ell_2\big((\partial_0^cT_0)_t(\vec0)
 \chi_0(\vec0)^T\big)(\lambda^TCW\lambda)^l}(0)
\Bigg\}.
\end{aligned}}
\tag{16}
\]

Every factor in (16) belongs to the trivial total character. Each
factor of \(N^{-3}\) comes from the original point probe's exact
Fourier inversion; it is not a new physical source normalization.
Substituting both complete lines of (14) into (16) gives the full
reflected defect with every independent binomial insertion in (13).
All corresponding staggered bilocals remain neutral. There is no
mixed-character term in (16) to which the zero following (7) applies.

At the first cutoff the exact field and insertion counts are

\[
12\cdot36^4=20155392,\qquad
6\cdot36^4-1=10077695,\qquad
(6\cdot36^4)^2-1=101559956668415.
\tag{17}
\]

The final number counts the complete allowed ordered degree pairs.
The finite character checker does not materialize those physical
source coefficients; the proof above retains their entire finite
sum symbolically.

## 6. The actual surviving four signed products

For this section only, a superscript
\((\lambda^TCW\lambda)^k\) on an original hatted readout
means that the entire displayed polynomial is inserted in that
readout's complete Berezin integral. It denotes the same insertion
used explicitly in (16), not a new source or a scalar multiplier.
Each history has its own full Majorana variables and insertion.

The [full source relation][center] holds before Haar integration
and with every insertion:

\[
\begin{aligned}
\widehat s_1^{(\lambda^TCW\lambda)^k}
 &=\partial_0^c\widehat c_2^{(\lambda^TCW\lambda)^k}
       -2\widehat\tau_1^{(\lambda^TCW\lambda)^k},\\
\widehat s_2^{(\lambda^TCW\lambda)^k}
 &=\partial_0^c\widehat c_1^{(\lambda^TCW\lambda)^k}
       -2\widehat\tau_2^{(\lambda^TCW\lambda)^k}.
\end{aligned}
\tag{18}
\]

The insertion is global and independent of the sink time, so the
centered difference in (18) differentiates only its original sink.
Both boundary pieces remain. The pure electric part obeys

\[
\begin{aligned}
&\sum_{\substack{0\le k,l\le6N^4-1\\k+l\ge1}}
\frac{
\widehat\tau_1^{(\lambda^TCW\lambda)^k}
\widehat\tau_2^{(\lambda^TCW\lambda)^l}
-\widehat\tau_2^{(\lambda^TCW\lambda)^k}
\widehat\tau_1^{(\lambda^TCW\lambda)^l}}
{k!l!}=0.
\end{aligned}
\tag{19}
\]

This exchanges the complete independent histories and k,l in a
symmetric finite sum. Terms with k=l cancel directly; the ordered
pair k,l cancels with l,k when k differs from l. No one insertion
is deleted, and no termwise cancellation is claimed at unequal
degrees. This is an algebraic exchange identity, not a consequence
of a forbidden spatial character.

Using (18)–(19), the same defect is a sum of the complete electric
readout in one history times the full magnetic combination in the
other. Apply the inherited two-slice center change independently
to both histories. The insertion remains unchanged under this
link-center operation. In the exchanged two terms, relabel k,l
within their complete symmetric finite sum. The exact result is

\[
\boxed{\begin{aligned}
\frac{P(0)}{[Z_N(0)c_2(0)]^2}
={}&-\frac1{4[Z_N(0)c_2(0)]^2}\int dU\,dV\,
\exp\!\left[-\beta_N\left(12N^4-
\sum_{p\notin\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)+x_p(V)]\right)\right]\\
&\times\sinh\!\left(\beta_N
\sum_{p\in\bigcup_{u=t-2}^{t+1}\mathrm{temporal}(u,u+1)}
[x_p(U)-x_p(V)]\right)\\
&\times\sum_{\substack{0\le k,l\le6N^4-1\\k+l\ge1}}
\frac1{k!l!}\Bigg\{\\
&\widehat\tau_1^{(\lambda^TCW\lambda)^k}(U,0)
 [\partial_0^c\widehat c_1^{(\lambda^TCW\lambda)^l}(V,0)
  -\widehat\tau_2^{(\lambda^TCW\lambda)^l}(V,0)]\\
&-\widehat\tau_2^{(\lambda^TCW\lambda)^k}(U,0)
 [\partial_0^c\widehat c_2^{(\lambda^TCW\lambda)^l}(V,0)
  -\widehat\tau_1^{(\lambda^TCW\lambda)^l}(V,0)]\\
&-\widehat\tau_1^{(\lambda^TCW\lambda)^l}(V,0)
 [\partial_0^c\widehat c_1^{(\lambda^TCW\lambda)^k}(U,0)
  -\widehat\tau_2^{(\lambda^TCW\lambda)^k}(U,0)]\\
&+\widehat\tau_2^{(\lambda^TCW\lambda)^l}(V,0)
 [\partial_0^c\widehat c_2^{(\lambda^TCW\lambda)^k}(U,0)
  -\widehat\tau_1^{(\lambda^TCW\lambda)^k}(U,0)]
\Bigg\}.
\end{aligned}}
\tag{20}
\]

Here \(x_p=\operatorname{tr}_{\mathbf2}(U_p)/2\) is the
original plaquette variable; its plaquette label is distinct from
the vector source momenta above. The factor minus one-quarter is
the inherited minus one-half paired-defect factor times the exact
one-half joint-center factor. The measure and complete source brace
must be treated with the point probe retained: the weight in (20)
is invariant under independent spatial translations, whereas a
fixed-gauge source with probe \(\chi(0)\) is not pointwise
invariant. Applying its complete integrated character resolution
(3)–(6) leaves only opposite sink/probe momenta separately in each
history. Every one of the four physical products survives those
two neutrality conditions (5) and (8).
The center sinh is odd under exchanging U,V, and the complete
summed brace is also odd. Equivalently the individual brace is
odd under \((U,k)\leftrightarrow(V,l)\). Their product is even.
History exchange does not
make its signed integral vanish.

The unmarked selected-staple signs can first be integrated exactly,
with their complete even factors. Under a spatial translation its
selected batch and all marks must be translated together; a fixed
noninvariant batch's conditional map need not commute with translation.
The complete conditional representation transforms with that batch,
and the law after the remaining full Haar integration is unchanged.
The exact two-slice center change retains the complete insertion and
all conditional even factors. These exact reexpressions do not change
the character conclusion or evaluate the signed remaining Haar integral.
If an ordered source contact enlarges the marked support, its entire
source-weighted conditional sign sum must be formed before squaring;
the enlarged support is not treated as source-independent.
No unweighted Haar
zero has been applied to a Wilson-weighted source.

## 7. Full-series resummation returns the original unknown center

The axial substitution in the [inherited zero-mass defect][anchor]
preserves each gauge history and the original spin boundaries. The
full electric and magnetic spinors both acquire \(i\gamma_5\),
as does their full probe. Keeping
\(\gamma_5^TC\gamma_5=C\) and
\(\gamma_5^TC\gamma_0\gamma_5=-C\gamma_0\), the complete
finite insertion sums satisfy, at every gauge history,

\[
\begin{aligned}
&\sum_{k=0}^{6N^4-1}\frac1{k!}
\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
=-\widehat{\ell_1((\partial_0^c\chi^E)_t\chi(0)^T)}(U,0),\\
&\sum_{k=0}^{6N^4-1}\frac1{k!}
\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)
 (\lambda^TCW\lambda)^k}(U,0)
=+\widehat{\ell_2((\partial_0^c\chi^E)_t\chi(0)^T)}(U,0),\\
&\sum_{l=0}^{6N^4-1}\frac1{l!}
\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
=-\widehat{\ell_1((\partial_0^c\chi^B)_t\chi(0)^T)}(V,0),\\
&\sum_{l=0}^{6N^4-1}\frac1{l!}
\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)
 (\lambda^TCW\lambda)^l}(V,0)
=+\widehat{\ell_2((\partial_0^c\chi^B)_t\chi(0)^T)}(V,0).
\end{aligned}
\tag{21}
\]

The same four equations hold with U and V exchanged. They are
finite full-polynomial change-of-variable identities, including
every Pfaffian coefficient; they assign no numerical value to
any source. In each of the four products of (20), one readout
is ordinary and the other has gamma zero. Consequently its full
double insertion sum, including \(k=l=0\), is minus its
uninserted value. Removing only that constant pair gives exactly

\[
(+1)(-1)-1=(-1)(+1)-1=-2.
\tag{22}
\]

Thus every one of the four complete signed products has the
same nonconstant-sum multiplier minus two. Equations (21)–(22)
change the coefficient in (20) to
\((-1/4)(-2)=1/2\), exactly the original uninserted joint-center
formula. They do not produce a zero or a positive anchor. In the
[complete ordered-slab moment formula][moments], the corresponding
eight squared moduli keep precisely this same signed information;
the coefficient after ordering is minus one-half, and exact
complex polarization writes the brace as minus one-quarter of
the displayed difference of square groups. Their product is
plus one-eighth. Neither complete
moment has an established orientation relative to the other.

## 8. Full contacts, normalization, and remaining sign

The full Ward insertion contact is retained. In the original
notation it is

\[
\begin{aligned}
Q_\xi(\lambda^TCW\lambda)
={}&\frac2g\sum_x\xi_x^TC\gamma(F_x^a)(W\lambda)^a_x\\
&+\frac g2\sum_{x,\mu,a}\xi_x^TC\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}W+
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}W\right)\lambda\right],\\
Q_\xi\Sigma&=\frac1g\sum_x\xi_x^TC\gamma(F_x^a)\lambda_x^a,\\
Q_\xi(\lambda^TCW\lambda-16\Sigma)^k
&=k(\lambda^TCW\lambda-16\Sigma)^{k-1}
 [Q_\xi(\lambda^TCW\lambda)-16Q_\xi\Sigma].
\end{aligned}
\tag{23}
\]

The first two lines in the first contact contain the complete linear
and cubic Wilson contributions, including both transported link
endpoints. The last line retains the scalar contact generated by
actual mass reflection. The same formula with l holds independently
in the second history. Ordered source variations and every
coincident contact remain as in the original Ward identity. Spatial
translation carries the full parameter and all fields together;
it cannot declare one contact odd while omitting its partner.

All these equalities are complete finite Grassmann polynomial
identities. No inverse is divided out on a kernel stratum, no
Pfaffian coefficient changes sign convention, and no term is
replaced by an absolute Pfaffian. The original positive divisor is
the same actual \(Z_Nc_2\). Its inherited lower bound supplies no
sign to (20). To keep the [complete inherited history term][conditional]
explicit, \(\lambda_r\) below denotes the original transfer
eigenvalue, \(p_r\) its spatial momentum, and
\(E_{rs}=\log(\lambda_r/\lambda_s)\) for
\(\lambda_r>\lambda_s>0\). The mark \(T_\chi\) is the
original complete transferred current. The full retained term is

\[
\begin{aligned}
&\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:p_{r_1}=p_{s_1}=p_1\\\lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:p_{r_2}=p_{s_2}=p_2\\\lambda_{r_2}>\lambda_{s_2}}}
\frac{4(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
 (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}}{N^6Z_N^2c_2^2}
\sinh E_{r_1s_1}\sinh E_{r_2s_2}\\
&\quad\times\sinh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)
e^{-80N^3}
[(\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2]\\
&\quad\times\|\langle r_1|T_\chi|s_1\rangle\|^2
[\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
 \langle r_2|T_\chi|s_2\rangle].
\end{aligned}
\tag{24}
\]

Equation (24) retains its two independent state sums and both arcs.
The actual denominator still includes its equal-eigenvalue current
contributions, on which this derivative residual is zero.
Spatial neutrality
does not identify their two gaps, and the ordinary P=0 relation
does not cancel the weighted difference.

The first missing estimate is a one-sided value of the complete
signed integral (20), normalized by this actual current, or a
complete alternative original residual argument. No such value is
supplied by the character resolution. Neither an exact anchor,
same-mass endpoint bracket, determinant margin nor original
admissible small-ratio sequence follows here. Direct Ward, ledger,
original criteria, coupling family and character cutoff are unchanged.

## 9. Exact finite replay and scope

The companion verifier checks the complete one-dimensional character
identities at N=36 and at the first admitted odd period N=39,
including every character and the exact alternating coefficients.
Their three-dimensional tensor-product identity is (5); no physical
momentum coefficient is assigned a value. It also checks both
independent-history selection conditions, exact Fourier factors,
the full scalar/Wilson transformation, the general binomial
coefficient recurrence, the paired-degree exchange algebra and
the signed factor in (20), all eight complex moment squares, and
the four full-series chirality signs in (21). The square check
retains all eight source factors as independent formal coefficients;
it is not a physical moment evaluation. These are one joined algebraic method,
not numerical physical fixtures or a computation of a continuous
Haar mean. The analytic proof supplies all-period character and
polynomial identities; finite replay does not assert cutoff-uniform
physical signs. All imported source bytes are pinned in the
companion provenance record.

[ward]: ../../b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[staggered]: ../../b08_longitudinal_control_20261128/endpoints/full_source_mass_reflection.md
[anchor]: ../../b08_bv_anchor_20261130/reflection/complete_mass_reflection_anchor_audit.md
[center]: ../../b08_bv_longitudinal_20261130/haar/complete_joint_center_longitudinal_pairing.md
[moments]: ../moment/complete_paired_insertion_haar_moments.md
[conditional]: ../../b08_bv_conditional_20261130/conditional/complete_conditional_current_covariance.md
