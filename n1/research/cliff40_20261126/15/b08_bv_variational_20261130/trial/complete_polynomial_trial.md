# Complete electric polynomial trial in the original derivative Gram

30 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Input PR #239: dd7e11c123c06a6d04a54d472648f33054741565;
tree 5c256ff2f6a82e277b54bfe3851b45d70871029d.
Original Wilson–Majorana B08.3, Issue 149, task cliff40-15.

This calculation supplies an explicit physical polynomial trial, its
complete sewn norm and interference, and new integrated bounds for the
first and second magnetic moments of the double commutator. The bounds
retain the actual current divisor. They do not establish a positive
variational certificate on the original possible-zero set.

The coordinator suggested the explicit coefficient in (2), using the
inherited upper transfer norm, and emphasized the exact cancellation
of the electric cross term in (19). The author derived the complete
polynomial contractions, magnetic moment estimates and normalized
trial bounds. The companion interference calculation independently
examines the full source contacts. No original source is replaced.

## 1. An explicit trial on the complete physical space

Keep the original family
\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{1}
\]
The complete original transfer and source columns are
\(T,T_{\chi_a^E},T_{\chi_a^B},T_{\chi_a}\), with
\(T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B}\).
Their definitions, both electric temporal halves, full density,
source ordering and cubic contacts are the ones in the
[complete electric-row theorem][electric] and
[original current theorem][ward].
The differentiated density and both propagated source orders are
the complete ones in [the full commutator calculation][commutator].

The requested shifted column is
\(X_a=T_{\chi_a^E}+T_{\chi_a^B}/2\).
Choose the fully specified auxiliary trial
\[
\boxed{
H_a=T_{\chi_a^E}
 +e^{-80N^3}
 \left(T^2T_{\chi_a^E}-2TT_{\chi_a^E}T+T_{\chi_a^E}T^2\right)
=T_{\chi_a^E}+e^{-80N^3}[T,[T,T_{\chi_a^E}]] .
}
\tag{2}
\]
The coefficient is independent of the mass and has an exact value
at every allowed integer \(N\). It requires no computed physical
transfer eigenvalue. The [inherited normalization theorem][normalization]
gives \(\|T\|_{\mathrm{kin}}\le e^{40N^3}\), so for every physical
transition \(r>s>0\),
\[
0<e^{-80N^3}(r-s)^2
\le\frac{(r-s)^2}{\|T\|_{\mathrm{kin}}^2}
\le(1-s/r)^2<1.
\tag{3}
\]
Here \(r,s\) are the original full transfer eigenvalues. The
kinematic norm is used only for this bound. Every trace below is
physical.

All factors in (2) preserve the original physical state space and
spatial translation symmetry. The polynomial is real and symmetric
in left and right multiplication by \(T\), hence preserves the
complete coherent adjoint of the four-output electric mark.
Every common momentum and every state remains. Equal eigenvalues
give zero derivative, while their complete ordinary contribution
to \(c_2\) is unchanged.

## 2. Exact derivative Gram and the degree-two trial family

Use the requested derivative Gram on complete columns. Its original
normalization and both thermal arcs are
\[
\begin{aligned}
\langle H,X\rangle_D
=\frac1{4N^3Z_N}\sum_{k=0}^{t-1}
\operatorname{Re}\sum_a\operatorname{Tr}_{\mathrm{physical}}
\Big[&
[T,H_a]^\dagger T^{2t-3-k}[T,X_a]T^{t-3+k}\\
&+[T,H_a]^\dagger T^{2t-4-k}[T,X_a]T^{t-2+k}
\Big].
\end{aligned}
\tag{4}
\]
The squared norm means \(\|H\|_D^2=\langle H,H\rangle_D\).
This is the exact inherited real derivative form, extended to the
displayed bounded transfer polynomials. Its smallest thermal
exponent is \(t-3\ge9\). The original labels obey
\[
\|T_{\chi^E}\|_D^2=A,\qquad
\langle T_{\chi^E},T_{\chi^B}\rangle_D=C,\qquad
\|T_\chi\|_D^2=G_+,\qquad G_+=-\partial_0^cc_2(t).
\tag{5}
\]
All complete spinor outputs are contracted; no spinor component is
used as a substitute readout.

Every real symmetric polynomial of total degree at most two in
left and right multiplication of the electric mark is a real
linear combination of the following four complete columns:
\[
\begin{gathered}
T_{\chi_a^E},\qquad
\frac{e^{-40N^3}}2(TT_{\chi_a^E}+T_{\chi_a^E}T),\\
\frac{e^{-80N^3}}2(T^2T_{\chi_a^E}+T_{\chi_a^E}T^2),\qquad
e^{-80N^3}TT_{\chi_a^E}T .
\end{gathered}
\tag{6}
\]
Their corresponding transition multipliers are
\(1\), \(e^{-40N^3}(r+s)/2\),
\(e^{-80N^3}(r^2+s^2)/2\), and
\(e^{-80N^3}rs\). The three nonconstant multipliers lie in
\((0,1]\). The degree-one direction therefore has an immediate
complete norm bound by \(A\), but no additional small-gap factor
in its magnetic interference. The double-commutator combination
in (2) supplies the factor \((1-s/r)^2\) in (3), which gives the
new estimates below.

The verifier multiplies all ten unordered pairs of the four
polynomials in (6), including every cross term, before checking
the trial (2). This is an exact computation of transfer-polynomial
coefficients, not an assignment of physical spectral data.

## 3. Complete sewn interference and norm

There is a useful direct trace expression for the interference of
the direction \(H-T_{\chi^E}\) with any original complete real
column \(T_\Psi\), in particular with \(T_{\chi^E}\) or
\(T_{\chi^B}\):
\[
\boxed{\begin{aligned}
&\left\langle e^{-80N^3}[T,[T,T_{\chi^E}]],T_\Psi\right\rangle_D\\
={}&\frac{e^{-80N^3}}{N^3Z_N}\operatorname{Re}
\sum_a\operatorname{Tr}_{\mathrm{physical}}\Big[
 \frac12T^{2t+1}T_{\chi_a^E}^\dagger T^{t-3}T_{\Psi_a}
 -T^{2t}T_{\chi_a^E}^\dagger T^{t-2}T_{\Psi_a}\\
&\hspace{71pt}
 +T^{2t-2}T_{\chi_a^E}^\dagger T^tT_{\Psi_a}
 -\frac12T^{2t-3}T_{\chi_a^E}^\dagger T^{t+1}T_{\Psi_a}
\Big].
\end{aligned}}
\tag{7}
\]
Before the centered difference, the three polynomial terms have
coefficients \(1,-2,1\) at separations \(t,t+1,t+2\), with total
transfer power \(N+2\) after including both complete marks.
The centered difference combines the six terms into exactly
\(1/2,-1,1,-1/2\) at \(t-1,t,t+2,t+3\), yielding (7).

The complete squared norm of the same direction is
\[
\boxed{\begin{aligned}
&\left\|e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2\\
={}&\frac{e^{-160N^3}}{N^3Z_N}\operatorname{Re}
\sum_a\operatorname{Tr}_{\mathrm{physical}}\Big[
 \frac12T^{2t+3}T_{\chi_a^E}^\dagger T^{t-3}T_{\chi_a^E}
 -2T^{2t+2}T_{\chi_a^E}^\dagger T^{t-2}T_{\chi_a^E}\\
&\hspace{53pt}
 +\frac52T^{2t+1}T_{\chi_a^E}^\dagger T^{t-1}T_{\chi_a^E}
 -\frac52T^{2t-1}T_{\chi_a^E}^\dagger T^{t+1}T_{\chi_a^E}\\
&\hspace{53pt}
 +2T^{2t-2}T_{\chi_a^E}^\dagger T^{t+2}T_{\chi_a^E}
 -\frac12T^{2t-3}T_{\chi_a^E}^\dagger T^{t+3}T_{\chi_a^E}
\Big].
\end{aligned}}
\tag{8}
\]
All nine products of the three terms of the double commutator occur.
Cyclicity combines them into coefficients \(1,-4,6,-4,1\) before
the centered difference. The difference gives
\(1/2,-2,5/2,0,-5/2,2,-1/2\), including the exact central
cancellation, at separations \(t-1,\ldots,t+5\).
Equation (8) is nonnegative by (4), despite its alternating trace
representation. Its value is strictly positive because \(A>0\)
by the inherited [complete derivative Gram][strict], and the
multiplier in (3) is positive on every nonzero-gap transition.

Equations (7)–(8), with (7) also evaluated at \(\Psi=\chi^E\),
give the entire trial norm:
\[
\begin{aligned}
\|H\|_D^2={}&A+
2\left\langle T_{\chi^E},
 e^{-80N^3}[T,[T,T_{\chi^E}]]\right\rangle_D\\
&+\left\|e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2.
\end{aligned}
\tag{9}
\]
The extra powers are insertions of the same \(T(\beta_N,m)\)
inside the auxiliary trial. Neither (7) nor (8) changes
\(Z_N\) to a partition at \(N+2\) or \(N+4\), or changes the
coupling to \(\beta_{N+2}\) or \(\beta_{N+4}\).
The complete original Pfaffian/source coefficients and every
intervening canonical density remain.

## 4. New complete magnetic polynomial moments

The exact original four-output magnetic source satisfies
\[
\sum_a\widehat{\chi_a^B}^{\,\dagger}\widehat{\chi_a^B}
=\sum_a\widehat{\chi_a^B}\widehat{\chi_a^B}^{\,\dagger}
\preceq\frac{24N^3}{1+m}I.
\tag{10}
\]
The hats here have their inherited meaning: they include the entire
spatially summed magnetic source and the full density. Its exact
scalar is the original
\(2\sum_{i<j}F_{ij}^{T}B_m^{-1}F_{ij}\), with every spatial and
color cross term retained. The [two-orientation argument][bands]
uses both row budgets in (10) once.

For \(r>s>0\), put \(x=s/r\) only for the scalar weight calculation.
The complete paired middle-source weight, divided by \(r^N+s^N\),
is
\[
\frac12
\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}}.
\]
Multiplication by the first or second power of (3) then proves
\[
\boxed{\begin{aligned}
0<&\left\langle T_{\chi^B},
 e^{-80N^3}[T,[T,T_{\chi^B}]]\right\rangle_D\\
&\le\frac{12}{1+m}
 \sup_{0<x<1}\frac{x^{t-1}(1-x)^2(1-x^2)(1-x^t)}
                         {1+x^{3t}}\\
&\le\frac{648}{1+m}
       \frac{(t-1)^{t-1}}{(t+2)^{t+2}},\\[3pt]
0<&\left\|e^{-80N^3}[T,[T,T_{\chi^B}]]\right\|_D^2\\
&\le\frac{12}{1+m}
 \sup_{0<x<1}\frac{x^{t-1}(1-x)^4(1-x^2)(1-x^t)}
                         {1+x^{3t}}\\
&\le\frac{75000}{1+m}
       \frac{(t-1)^{t-1}}{(t+4)^{t+4}} .
\end{aligned}}
\tag{11}
\]
These are bounds on complete physical integrated moments. No
transition interval has been selected. Strict positivity uses the
inherited noncommuting full magnetic mark and the positive
multipliers, and supplies no useful positive numerical lower bound.

To verify the last lines, bound \(1+x\le2\) and
\((1-x^t)/(1+x^{3t})\le1\).
The two remaining maxima are those of
\(x^{t-1}(1-x)^3\) and \(x^{t-1}(1-x)^5\).
Their unique maximizing points are respectively
\((t-1)/(t+2)\) and \((t-1)/(t+4)\).
Multiplication by 24 gives
\(24\cdot3^3=648\) and \(24\cdot5^5=75000\).

For the sharper two-orientation bounds, the logarithmic derivative
with respect to \(E=-\log x\) is, respectively,
\[
\begin{aligned}
&-(t-1)+\frac{2}{e^E-1}
 +\frac{2}{e^{2E}-1}
 +\frac{t}{e^{tE}-1}
 +\frac{3t}{e^{3tE}+1},\\
&-(t-1)+\frac{4}{e^E-1}
 +\frac{2}{e^{2E}-1}
 +\frac{t}{e^{tE}-1}
 +\frac{3t}{e^{3tE}+1}.
\end{aligned}
\tag{12}
\]
Each decreases strictly from positive infinity to \(-(t-1)\).
Thus each scalar maximum is unique. At \(t=12\), exact rational
bisection gives
\[
\begin{aligned}
\frac{1169935035612154209710183967}{10^{30}}
&<
\sup_{0<x<1}
 \frac{x^{11}(1-x)^2(1-x^2)(1-x^{12})}{1+x^{36}}
<
\frac{1169935035612154209710183968}{10^{30}},\\
\frac{80733985049989808991702775}{10^{30}}
&<
\sup_{0<x<1}
 \frac{x^{11}(1-x)^4(1-x^2)(1-x^{12})}{1+x^{36}}
<
\frac{80733985049989808991702776}{10^{30}}.
\end{aligned}
\tag{13}
\]
Multiply these scalar upper endpoints by \(12/(1+m)\) for the
corresponding physical upper bounds in (11). These fractions are
weight maxima, not evaluated interacting moments.

## 5. Actual-current-normalized norm and interference bounds

The double commutator is symmetric in the two transfer eigenvalues.
It can therefore be moved from one entire column to the other
inside (4), without commuting a source through a thermal arc.
Cauchy–Schwarz and (11) give the integrated electric comparison
\[
\boxed{
\frac{
\left|\left\langle
e^{-80N^3}[T,[T,T_{\chi^E}]],T_{\chi^B}
\right\rangle_D\right|}
{\sqrt{A\,c_2(t)}}
\le
\left[
\frac{75000}{(1+m)c_2(t)}
\frac{(t-1)^{t-1}}{(t+4)^{t+4}}
\right]^{1/2}.
}
\tag{14}
\]
This controls the full signed interference magnitude. It does not
assign its sign or replace \(A\) by a coefficient envelope.

For a certified norm of the actual trial, use
\(T_{\chi^E}=T_\chi-T_{\chi^B}\) inside (2).
The multiplier of the full current is between one and two.
The magnetic squared norm has all three terms, its unmodified
norm and the two moments in (11). The inherited
\[
\|T_{\chi^B}\|_D^2<\frac{156}{25(1+m)t},
\qquad
\frac{G_+}{c_2(t)}
\le\sinh\!\left[3N^3(2240+64\log\beta_N)\right]
\]
therefore imply the complete upper bound
\[
\boxed{\begin{aligned}
\frac{\|H\|_D}{\sqrt{c_2(t)}}\le{}&
2\sqrt{\sinh\!\left[3N^3(2240+64\log\beta_N)\right]}\\
&+\left\{\frac1{(1+m)c_2(t)}
\left[
\frac{156}{25t}
+1296\frac{(t-1)^{t-1}}{(t+2)^{t+2}}
+75000\frac{(t-1)^{t-1}}{(t+4)^{t+4}}
\right]\right\}^{1/2}.
\end{aligned}}
\tag{15}
\]
The norm of the direction alone also obeys
\[
\frac{\|H-T_{\chi^E}\|_D}{\sqrt{c_2(t)}}
\le
\sqrt{\sinh\!\left[3N^3(2240+64\log\beta_N)\right]}
+\left[
\frac{75000}{(1+m)c_2(t)}
\frac{(t-1)^{t-1}}{(t+4)^{t+4}}
\right]^{1/2}.
\tag{16}
\]

For a completely numerical upper envelope at each \(N,m\), the
inherited theorem gives
\[
\frac1{c_2(t)}\le N^3e^{2240N^4}\beta_N^{64N^4}.
\tag{17}
\]
Substituting this proved inequality in the right sides of
(14)–(16) produces explicit finite bounds. Their left sides keep
the actual current divisor. This is a very large upper envelope
and supplies no positive variational margin. The prescribed
cutoff, mass and physical source are unchanged.
In particular the completely specified trial (2) satisfies
\[
\begin{aligned}
\frac{\|H\|_D^2}{c_2(t)}
\le\Bigg\{&
2\sqrt{\sinh\!\left[3N^3(2240+64\log\beta_N)\right]}\\
&+\left[\frac{N^3e^{2240N^4}\beta_N^{64N^4}}{1+m}
\left(
\frac{156}{25t}
+1296\frac{(t-1)^{t-1}}{(t+2)^{t+2}}
+75000\frac{(t-1)^{t-1}}{(t+4)^{t+4}}
\right)\right]^{1/2}\Bigg\}^{\,2}.
\end{aligned}
\tag{17a}
\]

The opposite polynomial has multiplier
\(1-e^{-80N^3}(r-s)^2\) between zero and one. Its complete norm
therefore satisfies the additional bound
\[
\begin{aligned}
&\left\|T_{\chi^E}-e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D
\le\sqrt A,\\
&\frac{
\left\|T_{\chi^E}-e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D}
{\sqrt{c_2(t)}}\\
&\qquad\le
\sqrt{\sinh\!\left[3N^3(2240+64\log\beta_N)\right]}
+\sqrt{\frac{156}{25(1+m)t\,c_2(t)}}.
\end{aligned}
\tag{17b}
\]
Its norm follows from (9) with the electric cross term negated;
all nine products in (8) remain. The squared magnetic part in this
opposite trial is exactly its unmodified norm minus twice the
first moment in (11) plus the second moment in (11). Since the
second moment is no larger than the first, it is bounded above
by the original magnetic norm used in (17b).

## 6. The signed pairing still required by the trial

The complete current identity gives an exact signed decomposition:
\[
\boxed{\begin{aligned}
&\left\langle
e^{-80N^3}[T,[T,T_{\chi^E}]],T_{\chi^B}
\right\rangle_D\\
={}&\operatorname{Re}\left\langle
T_\chi,e^{-80N^3}[T,[T,T_{\chi^B}]]
\right\rangle_D\\
&-\left\langle
T_{\chi^B},e^{-80N^3}[T,[T,T_{\chi^B}]]
\right\rangle_D.
\end{aligned}}
\tag{18}
\]
The second term is strictly positive and is bounded above in (11).
The first term contains the complete actual current, both full
thermal arcs and all original source contacts. It has no evaluated
signed lower bound here. Its absolute value is bounded by
\(\sqrt{G_+}\) times the square root of the second bound in (11).
Neither this magnitude bound nor the positive subtraction signs
the difference.

The exact excess of the trial certificate over the magnetic quarter is
\[
\boxed{\begin{aligned}
&2\langle H,X\rangle_D-\|H\|_D^2
-\tfrac14\|T_{\chi^B}\|_D^2\\
={}&A+C-\tfrac14\|T_{\chi^B}\|_D^2\\
&+\left\langle
e^{-80N^3}[T,[T,T_{\chi^E}]],T_{\chi^B}
\right\rangle_D
-\left\|e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2\\
={}&A+C-
\left\|\tfrac12T_{\chi^B}
       -e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2.
\end{aligned}}
\tag{19}
\]
In particular the entire electric cross term cancels; it cannot
be claimed as an extra positive gain. Equations (7)–(8) give the
complete remaining terms, rather than replacing them by a
selected-transition calculation.

For any real parameter \(u\), replacing the direction in (2) by
\(u\) times itself gives exactly
\[
\begin{aligned}
&A+C-\tfrac14\|T_{\chi^B}\|_D^2\\
&\quad+u\left\langle
e^{-80N^3}[T,[T,T_{\chi^E}]],T_{\chi^B}
\right\rangle_D
-u^2\left\|e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2.
\end{aligned}
\tag{20}
\]
The quadratic coefficient is strictly negative by (8).
Optimizing this expression requires the actual signed overlap
and actual squared norm, not merely their upper bounds.
No mass-dependent optimizing value is inserted without those
physical evaluations.

In particular the two explicitly available choices \(u=1,-1\)
give the exact pair of excesses
\[
\begin{aligned}
A+C-\tfrac14\|T_{\chi^B}\|_D^2
&\ \mathbin{\pm}\left\langle
e^{-80N^3}[T,[T,T_{\chi^E}]],T_{\chi^B}
\right\rangle_D\\
&-\left\|e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2.
\end{aligned}
\tag{20a}
\]
Their larger value has the absolute value of the displayed
interference in place of its signed value. It is still unevaluated.
The positive first magnetic moment in (18) helps the minus choice
and hurts the plus choice, while the signed complete-current
pairing remains in both. An upper bound on its magnitude selects
neither a positive excess nor an optimizing sign.

On the original \(P=0\) set, the unchanged gate remains
\(\delta/W=(A+C)/G_+\). The trial has supplied no positive lower
bound for (19), at those masses or uniformly on the cap.
No separate sign \(C>0\) is assumed. A sufficient signed
current–magnetic pairing in (18), or another executed complete
trial whose excess is positive, is still missing. Original
numerator endpoints, determinant margin and admissible
small-ratio sequence remain open. Ward, ledger, both histories
and the reviewed score \(1011/25=40.44\) are unchanged.

## Verification and source scope

One primary exact method group checks all degree-two polynomial
products, every term of the sewn interference and nine-term norm,
both centered thermal orientations at admitted odd and even
periods, the complete magnetic moment constants and the exact
rational maxima in (13), and the signed variational cancellation.
The analytic application of the original full magnetic row budget
establishes (11) for every admitted \(N,m\). Finite polynomial
checks do not evaluate a physical transfer spectrum, Haar center
or Pfaffian source coefficient.

Seven full inherited input texts are matched to their exact paths,
byte lengths and Git blobs in the immutable PR #239 tree.
The author's proof, verifier, provenance and receipt are bound
separately. Distinct review will be recorded before publication.
New completion credit: zero.

[electric]: inputs/complete_integrated_electric_row_bound.md
[ward]: inputs/current_and_ward.md
[normalization]: inputs/complete_current_absolute_normalization.md
[strict]: inputs/original_electric_magnetic_derivative_gram.md
[bands]: inputs/complete_actual_two_gap_bounds.md
[commutator]: inputs/full_density_propagated_commutators.md
