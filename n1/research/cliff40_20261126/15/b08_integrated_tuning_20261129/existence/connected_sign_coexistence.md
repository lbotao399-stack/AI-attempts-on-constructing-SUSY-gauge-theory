# Coexistence from a connected family of actual integrated endpoint signs

29 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/tuned_family_30`.
Scientific input: PR 206, `926790a20b0a4c34694dc5d56a027a00891b66a7`.
Original independent Wilson–Majorana mass-tuning lane, Issue 149.

**Status.** The theorem below reduces coexistence with a nonzero original
Ward determinant to a connected family of actual integrated endpoint
signs, except at a discrete set of gauge parameters. Persistent common
mass factors are allowed. The required physical endpoint signs have
not been proved. No tuned trajectory, fixed-coupling endpoint sign,
or score increment is asserted.

## 1. The unchanged original functions

Throughout, retain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\beta=4/g^2>4,\qquad |m|\le1/2592.
\tag{1}
\]

The existing unnormalized Ward numerator and determinant are

\[
\begin{aligned}
P(m,\beta)
 &=\widehat s_2(m,\beta)\widehat\tau_1(m,\beta)
   -\widehat s_1(m,\beta)\widehat\tau_2(m,\beta),\\
\widehat\delta(m,\beta)
 &=\widehat c_1(m,\beta)\widehat\tau_2(m,\beta)
   -\widehat c_2(m,\beta)\widehat\tau_1(m,\beta),\\
\widehat\delta&=Z_N^2\delta_N,\qquad
\mathfrak m_N=P/\widehat\delta.
\end{aligned}
\tag{2}
\]

Every hatted entry is its complete original compact gauge integral
with the oriented Majorana Pfaffian and its full source insertion.
Products in (2) use independently integrated amplitudes. The full
four-spinor matrices, all clover leaves, electric and magnetic terms,
their interference, both thermal orientations, and the original
separated time difference remain those of PR 206. Algebraic division
below does not alter the action, integration law, sources, or definition
of an admissible mass: every final mass still has
\(\widehat\delta\ne0\).

The inherited physical partition is strictly positive on the signed
cap; see equation (5) of
[the original common-zero calculation](inputs/original_ward_common_zero_geometry.md).
Thus \(\widehat\delta\ne0\) and \(\delta_N\ne0\) are equivalent
throughout the physical domain used here.

At fixed period, these are polynomials in the original bare mass
whose coefficients are entire functions of \(\beta\), real on the real
axis. Indeed the Grassmann integral is a finite polynomial, and every
coefficient is a compact Haar integral of a continuous coefficient
times \(e^{-\beta S_W/4}\). On every bounded complex parameter set,
the compact integration domain gives uniform domination of this
exponential and each of its derivatives. Thus differentiation under
the full integral proves the coefficient analyticity. No division by
a background Wilson matrix is used.

The previously proved complete coefficient calibrations give

\[
\begin{aligned}
\deg_m P&=12N^4-2N/3,\\
[m^{12N^4-2N/3}]P
&\ge\frac{288e^{-48\beta N^4}}
              {(10816\beta^2)^{2N/3}}>0,\\
\deg_m\widehat\delta&=12N^4-2N/3-1,\\
[m^{12N^4-2N/3-1}]\widehat\delta
&\ge\frac{3072e^{-48\beta N^4}}
              {(10816\beta^2)^{2N/3}}>0.
\end{aligned}
\tag{3}
\]

The square brackets extract the stated mass coefficient. In particular
neither degree drops at a real parameter in (1). These inherited
formulas are used only to control the analytic polynomial family;
their signs do not determine an endpoint value.
The exact sources are [the numerator calibration](inputs/full_ward_numerator_calibration.md),
equation (3), and [the determinant calibration](inputs/absolute_original_determinant_anchor.md),
equations (3)–(4).

## 2. The exact extra hypothesis and the conclusion

Fix one admitted period. Consider one connected open real interval
of \(\beta>4\). On that same interval suppose there are continuous
real mass endpoints, written with the original endpoint notation
\(m_-(\beta),m_+(\beta)\), such that

\[
-1/2592\le m_-(\beta)<m_+(\beta)\le1/2592,
\qquad
P(m_-(\beta),\beta)<0<P(m_+(\beta),\beta).
\tag{4}
\]

Assume also that at one parameter in this connected interval the
**whole closed bracket between these same endpoints** has
\(\widehat\delta\ne0\). Nonvanishing merely at its endpoints is
insufficient. Section 6 supplies the inherited full-cap seed at
sufficiently large \(\beta\), so this seed condition holds whenever
the connected interval in (4) reaches that fixed-period range.

The connected-interval hypothesis (4) is stronger than the original
endpoint clauses at a prescribed running family. It is a sufficient
route to coexistence, not an added acceptance requirement. Signs
only at a target parameter and at a separate seed do not imply (4).

**Theorem.** Outside a discrete subset of the connected interval,

\[
\boxed{
\inf_{\substack{m_-(\beta)<m<m_+(\beta)\\
                    \widehat\delta(m,\beta)\ne0}}
\left|\frac{P(m,\beta)}{\widehat\delta(m,\beta)}\right|=0.}
\tag{5}
\]

There is either an actual regular zero, or nearby actual regular
masses with quotient tending to zero. A common zero itself is never
declared admissible. The theorem makes no claim that a particular
prescribed parameter avoids the discrete exceptional set.

## 3. The generic common factor has no parameter poles

Use the field of ratios of real analytic functions on this connected
parameter interval, with a denominator that is not identically zero.
A quotient in this field can have only isolated real poles. The
notation \(\gcd_m(P,\widehat\delta)\) below means the **monic greatest
common divisor as polynomials in \(m\) over this field**. It is not
recomputed separately at each real parameter. Polynomial Euclidean
division over the field proves its existence and uniqueness. Its
coefficients and the quotient coefficients are ratios of analytic
functions.

At every parameter away from their initially isolated possible
poles, each complex root of this monic divisor is a root of \(P\),
with no greater multiplicity. On any sufficiently small closed
parameter interval around a possible pole, (3) bounds the leading
coefficient of \(P\) away from zero. Its remaining analytic
coefficients are bounded. The ordinary monic polynomial root bound
therefore bounds all its roots by one plus the largest absolute
monic coefficient on that parameter interval. This follows directly
by comparing the leading power with the geometric sum of all smaller
powers outside that radius.

The degree of the generic monic divisor is fixed. Its coefficients
are elementary symmetric sums of a fixed number of these bounded
roots. They are consequently bounded on the punctured real
parameter interval. A meromorphic function with a genuine pole has
a nonzero negative Laurent coefficient and is unbounded there.
Every apparent coefficient pole is therefore removable.

Thus the generic monic divisor extends real analytically across
every exceptional parameter, with its degree unchanged. Divide
\(P\) and \(\widehat\delta\) by this monic analytic polynomial.
Long division requires no division by any parameter-dependent
coefficient and produces analytic coefficients in both quotients
and both remainders. The remainders vanish on the dense set where
the original field identities hold, and hence vanish identically.
Consequently the exact factorizations

\[
\begin{aligned}
P&=\gcd_m(P,\widehat\delta)
                  \frac{P}{\gcd_m(P,\widehat\delta)},\\
\widehat\delta&=\gcd_m(P,\widehat\delta)
             \frac{\widehat\delta}{\gcd_m(P,\widehat\delta)}
\end{aligned}
\tag{6}
\]

hold at every real parameter of the interval, with analytic
polynomial factors. The leading coefficients of the two quotient
polynomials equal the corresponding original leading coefficients,
because the common divisor is monic. Both quotient degrees are
therefore fixed as well. Extra common factors can occur at isolated
parameter values; no assertion excludes them.

## 4. Endpoint parity survives a persistent common factor

At the seed, (6) and the absence of determinant zeros on the whole
bracket imply that the monic common divisor has no zero there.
Its real values at the two endpoints have the same sign. At every
other parameter, (4) and (6) imply that neither endpoint value of
the divisor can vanish. Its two endpoint values are continuous
functions of the parameter, including the removable singularities
treated in Section 3. Connectedness gives

\[
\gcd_m(P,\widehat\delta)(m_-(\beta),\beta)
\gcd_m(P,\widehat\delta)(m_+(\beta),\beta)>0
\tag{7}
\]

throughout the interval. Dividing (4)'s endpoint product by (7)
therefore gives

\[
\left.\frac{P}{\gcd_m(P,\widehat\delta)}\right|_{m=m_-(\beta)}
\left.\frac{P}{\gcd_m(P,\widehat\delta)}\right|_{m=m_+(\beta)}<0.
\tag{8}
\]

The reduced numerator has an interior real root at every parameter.
A persistent common factor may enter the bracket in pairs or in
even multiplicity; (7) requires no absence of such interior zeros.
It preserves only the endpoint sign product, which is sufficient
for (8).

## 5. Only the quotient resultant creates exceptions

The resultant of two mass polynomials is the determinant of their
Sylvester matrix. For fixed nonzero leading coefficients it vanishes
exactly when they have a common complex root; if one polynomial is a
nonzero constant, this statement has its usual constant-polynomial
interpretation. Consider the following analytic function of the
parameter:

\[
\operatorname{Res}_m\!\left(
  \frac{P}{\gcd_m(P,\widehat\delta)},
  \frac{\widehat\delta}{\gcd_m(P,\widehat\delta)}
\right).
\tag{9}
\]

The quotients are relatively prime over the analytic fraction field
by definition of the greatest common divisor. Their resultant is
therefore nonzero in that field. Section 3 shows it is an analytic
function, so it is not identically zero. Its real zeros form a
discrete subset of the connected interval. This argument says
nothing about the original resultant
\(\operatorname{Res}_m(P,\widehat\delta)\), which may vanish
identically because of a persistent common factor.

At a parameter outside the zero set of (9), any real root supplied
by (8) has nonzero reduced denominator. If the common divisor is
also nonzero there, it is an admissible exact root of (2). If the
common divisor vanishes there, continuity of the reduced ratio gives
zero as the limit of \(P/\widehat\delta\) along original regular
masses approaching that root. Such regular masses exist arbitrarily
close: the fixed-parameter determinant is a nonzero polynomial by
(3) and has only finitely many real zeros. The root is in the open
bracket, so these masses remain inside it. This proves (5), including
the common-zero case without accepting the common-zero point.

No bound on the current mixing coefficient is used. The original
acceptance permits this nearby-residual alternative; its separate
mixing quotient may be unbounded.

## 6. What is already available at a fixed-period seed

The inherited complete physical reference determinant satisfies

\[
\delta_{N,0}(m)>0\qquad
(3\mid N,\ N\ge36,\ |m|\le1/2592).
\tag{10}
\]

The exact formula and strict bound are equation (26) of
[the all-period reference proof](inputs/all_period_reference_determinant.md).
Its \(m\)-dependence is continuous on this compact cap, so its
minimum is strictly positive. Section 1 of
[the fixed-period compact limit](inputs/compact_ward_root.md)
gives uniform cap convergence of the full readouts after division
by \(g^2\). Their determinant consequently satisfies

\[
\lim_{g\downarrow0}\ \sup_{|m|\le1/2592}
\left|g^{-4}\delta_N(m,g)-\delta_{N,0}(m)\right|=0
\qquad\text{at each fixed }N.
\tag{11}
\]

For every such fixed period, (10)–(11) give a sufficiently small
positive coupling range on which \(\delta_N>0\) throughout the
whole original cap. The original signed partition is nonzero there,
so \(\widehat\delta=Z_N^2\delta_N\) is nonzero as well. Equivalently,
each fixed period has a sufficiently large real \(\beta\) range
providing the full-cap seed needed in Section 2.

This seed is stronger than the small bracket supplied by the
inherited simple reference root. It follows from the separate
all-period determinant calculation and uniform fixed-period cap
limit, not from root simplicity alone. Neither input supplies a
period-uniform coupling threshold. Neither supplies (4) on the
connected interval from this seed to the logarithmic trajectory.

## 7. Conditional coexistence along one allowed coupling trajectory

Suppose the construction allows a nonempty open interval of fixed
positive values of \(K_0\), with

\[
\beta_N=4\log N/K_0>4
\tag{12}
\]

at all required periods. For each sufficiently large admitted
period suppose (4) has been proved on one connected parameter
interval that contains both its fixed-period seed and all values
in (12) as \(K_0\) ranges through that same allowed interval.
The endpoints and the parameter interval may depend on \(N\).

For each fixed \(N\), the exceptional parameter set in Section 5
is discrete and thus countable. The map
\(\beta\mapsto4\log N/\beta\) maps it to a countable set of
forbidden constants. The union over the countable set of admitted
periods remains countable. Every nonempty open real interval is
uncountable. One allowed constant \(K_0\) therefore avoids all
these exceptions simultaneously.

For this one constant, (5) supplies, at every period of the tail,
an original regular mass satisfying

\[
\boxed{
|m_N|\le1/2592,\qquad
\delta_N(m_N)\ne0,\qquad
\left|\mathfrak m_N(m_N)\right|<N^{-2}.}
\tag{13}
\]

The inequalities hold on an open set of regular masses, so a
rational mass can be selected at each period. It follows exactly
that

\[
g_N^2=\frac{K_0}{\log N},\qquad
N|\mathfrak m_N(m_N)|<\frac1N\longrightarrow0.
\tag{14}
\]

At any finite prefix excluded from the endpoint theorem, the
inherited nonzero determinant polynomial in (3) already permits
a regular cap mass. Finitely many residuals do not affect (14).
This finite-prefix argument is inherited regularity, not a new
tail estimate.

This is an existence deduction conditional on the missing actual
connected sign family. A countability argument does not by itself
identify an effective numerical \(K_0\), prove that \(K_0=1\)
works, or satisfy a separately prescribed physical output-coupling
equation. If the original construction fixes \(K_0\) independently,
one must check (9) at its sequence of values, or handle every
remaining exceptional period directly. If an effective selection
is required, suitable effective certificates for the analytic
data and forbidden values must additionally be supplied.

## 8. Why an isolated exceptional value cannot be discarded

The following exact polynomial control is a logical scope test,
not a Wilson integral or a substitute source law. With the existing
cap \(\varepsilon=1/2592\), take for this paragraph only

\[
P(m,\beta)=m(m+2\varepsilon),\qquad
\widehat\delta(m,\beta)=m+\beta-6,
\qquad 4<\beta<\infty.
\tag{15}
\]

Then

\[
P(-\varepsilon,\beta)=-\varepsilon^2<0,
\qquad P(\varepsilon,\beta)=3\varepsilon^2>0.
\tag{16}
\]

For \(\beta>6+\varepsilon\), the whole cap has positive
determinant. The generic monic common divisor is one, while

\[
\operatorname{Res}_m(P,\widehat\delta)
 =(6-\beta)(6-\beta+2\varepsilon).
\tag{17}
\]

At the exceptional parameter \(\beta=6\), every regular cap
mass satisfies

\[
\frac{P(m,6)}{\widehat\delta(m,6)}
 =m+2\varepsilon\ge\varepsilon>0.
\tag{18}
\]

Thus a connected signed bracket and a denominator-free seed do
not imply the desired conclusion at every parameter. The discrete
qualification in (5) is necessary. Multiplying both polynomials
in (15) by \((1+m^2)^{6N^4-N/3-1}\) gives exactly the degrees
in (3), positive leading coefficients, and the same ratio and
failure at \(\beta=6\). This does not realize the physical
lower coefficients or prove that a physical exception occurs.

## 9. Signs at a separate seed and target do not suffice

This second algebraic scope control was supplied independently by
`/root/acceptance_30`. In this section only, take

\[
\begin{aligned}
\widehat\delta(m,\beta)
 &=\left(m-\frac{\varepsilon(\beta-5)}2\right)
                 (m+2\varepsilon)(m-3\varepsilon),\\
P(m,\beta)
 &=\widehat\delta(m,\beta)
                 \left(m-\frac{\varepsilon(9-\beta)}2\right),
\qquad 5\le\beta\le9.
\end{aligned}
\tag{19}
\]

Both polynomials have fixed degrees and positive leading
coefficients. At the seed \(\beta=9\), every cap mass gives
\(m-2\varepsilon<0\), \(m+2\varepsilon>0\), and
\(m-3\varepsilon<0\). Thus the determinant is positive on
the whole cap, and the physical-ratio analogue is exactly \(m\).
The endpoint polynomials are, at every parameter of (19),

\[
\begin{aligned}
P(-\varepsilon,\beta)
 &=\varepsilon^4(\beta-3)(\beta-11)<0,\\
P(\varepsilon,\beta)
 &=\frac32\varepsilon^4(\beta-7)^2.
\end{aligned}
\tag{20}
\]

The target \(\beta=5\) has the same two strict endpoint signs
as the seed, but at every regular cap mass

\[
\frac{P(m,5)}{\widehat\delta(m,5)}
 =m-2\varepsilon\le-\varepsilon<0.
\tag{21}
\]

The generic common divisor is \(\widehat\delta\) itself and
the reduced denominator is one, so the reduced resultant never
vanishes. The missing hypothesis is precisely connected strict
endpoint signs: \(P(\varepsilon,7)=0\) separates the seed and
target. This is compatible with the theorem and demonstrates why
its sign-interval premise cannot be replaced by signs at two
disconnected parameter values. No entry of (19) is asserted to
equal a Wilson source integral.

## 10. Established scope

The new proof is Sections 2–5: the actual polynomial calibration
prevents coefficient poles and degree drops in the generic monic
common factor; a connected signed bracket anchored at an actual
denominator-free seed preserves its endpoint parity; the reduced
resultant leaves at most discrete parameter exceptions; and each
remaining parameter admits an actual regular zero or arbitrarily
small original regular residuals. The conditional countable-period
deduction in Section 7 then uses one allowed constant throughout.

The full-cap seed and finite-prefix regularity are inherited. No
actual connected sign bracket, prescribed-coupling exception
exclusion, full physical integral at \(N=36\), or original tuned
family has been constructed. The score remains 40.44, with zero
new completion credit requested. The ledger and PR 166 are unchanged.

Exact input copies and hashes are recorded in
[source_registry.json](source_registry.json). Independent analytic
review is recorded separately; no check of the algebraic control
is presented as evidence for a physical endpoint sign.
