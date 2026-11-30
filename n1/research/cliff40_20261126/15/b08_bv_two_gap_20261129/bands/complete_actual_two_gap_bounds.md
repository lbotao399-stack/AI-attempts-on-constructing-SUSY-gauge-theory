# Complete two-gap bounds at the actual current normalization

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Input PR #238, d2523fc3f19e31023578dde473d782831036443c,
tree 8f6df1afea6e9bf41b6636f923acabc8a212c36f.

This note partitions the unchanged complete transition Gram by two
energy thresholds. It proves actual-current-relative exponential
moments and low/high tails, sharpens the full magnetic thermal-weight
bound, and obtains complete electric and shifted-source tail estimates.
It supplies no positive lower value for the shifted square in a
prescribed middle band. Its required dominance over the magnetic
quarter remains unproved.

## 1. Original sources, all transitions, and the two thresholds

Keep
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\quad
\beta_N=4\log N.
\tag{1}
\]
The original \(T,Z_N,T_{\chi^E},T_{\chi^B},T_\chi\) and complete
coherent source map have their inherited meanings. Both electric
boundary orders, all original density/source/Wilson/cubic contacts,
the two thermal arcs and every physical state remain.

For a pair of full transfer eigenvalues \(r>s>0\), use the original
transition energy \(E=\log(r/s)>0\). Choose two bounds
\(0<E_-<E_+\). They only partition the full state sum:
\[
0<E\le E_-,\qquad E_-<E<E_+,\qquad E\ge E_+.
\tag{2}
\]
Every transition occurs once. Equal eigenvalues remain with zero
derivative and their full ordinary-current contribution.

A bracketed derivative form with an energy condition as a suffix below
means its contribution from that part of (2). It changes no source,
state space, transfer or field law. Every common momentum inside each
thermal trace remains; the two momenta and physical histories in a
product of readouts remain independent.

The original middle sources satisfy \(T_\Phi=T\widehat\Phi T\), where
the electric middle is the complete differential anticommutator,
not only its principal derivative. Thus the complete paired weight is
\[
\frac12(rs)^{t-1}(r^2-s^2)(r^t-s^t)
\tag{3}
\]
on the middle-source matrix elements. Equivalently it is
\(\frac12(rs)^{t-3}(r^2-s^2)(r^t-s^t)\) on the full two-step
matrix elements of \(T_\Phi\). No inverse thermal operator is applied.

Consequently, on every part of (2), the original electric row is exactly
\[
[A+C]_{\mathrm{part}}
=
\left[-\partial_0^c
 \left\langle\chi^E+\frac12\chi^B,\chi^E+\frac12\chi^B
 \right\rangle_t\right]_{\mathrm{part}}
-\frac14
 \left[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\right]_{\mathrm{part}}.
\tag{4}
\]
Here \(A,C,G_+=-\partial_0^cc_2\) are the original entries in the
[inherited electric-row theorem](inputs/complete_integrated_electric_row_bound.md).
All mixed terms of each square in (4) are retained.

## 2. A complete-source exponential transition moment

The inherited [full-current supplier](inputs/complete_current_transport_limit.md),
equations (1)–(3), gives
\[
\begin{aligned}
&\frac{\|T\|_{\mathrm{kin}}
 \sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
 {\sum_a\|T_{\chi_a}\|_2^2}
\le \exp\!\left[N^3(2240+64\log\beta_N)\right],\\
&\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2
=\sum_a\|T_{\chi_a}T^{-1/2}\|_2^2.
\end{aligned}
\tag{5}
\]
These are the established closed Hilbert–Schmidt extensions of the
complete source. The norm \(\|T\|_{\mathrm{kin}}\) is the inherited
kinematic upper norm; every source trace remains physical.

For every real moment order \(0\le q\le t-1\), the actual current obeys
\[
\boxed{\begin{aligned}
&\frac{\displaystyle
 \sum_{a,r,s}
 |\langle r|T_{\chi_a}|s\rangle|^2\,
 r^{t-2}s^{N-t-2}\,
 \exp\!\left(q|\log(r/s)|\right)}
 {N^3Z_Nc_2(t)}\\
&\quad\le
\left[
 \frac{\|T\|_{\mathrm{kin}}
       \sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
      {\sum_a\|T_{\chi_a}\|_2^2}
\right]^{3q}\\
&\quad\le
\exp\!\left[3qN^3(2240+64\log\beta_N)\right].
\end{aligned}}
\tag{6}
\]
The sum is the entire ordered physical sum, including all zero energy
differences. Its denominator is exactly the original long-current norm.

Here is the full normalization argument. For this scalar proof only
put \(u=r/\|T\|_{\mathrm{kin}}\), \(v=s/\|T\|_{\mathrm{kin}}\);
both belong to \((0,1]\). Pairing the two orientations gives the scalar
weight
\[
\frac12\left(u^{t-2}v^{2t-2}+u^{2t-2}v^{t-2}\right).
\tag{7}
\]
Normalize the complete short-time source coefficients by
\(\sum_a\|T_{\chi_a}\|_2^2\). The coherent adjoint makes these
weights symmetric under exchanging the two states.

Their average of (7) is at least
\[
\left[
 \frac{\|T\|_{\mathrm{kin}}
       \sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
      {\sum_a\|T_{\chi_a}\|_2^2}
\right]^{-(N-4)}.
\tag{8}
\]
This is precisely the complete bilateral Jensen inequality in
[the inherited normalization theorem](inputs/complete_current_absolute_normalization.md),
equations (6)–(8), after cancelling the common transfer scale.
It bounds a ratio in the same actual source measure; it does not
replace \(c_2\) by a bare scale or a different physical current.

When \(u\ge v\), multiplying (7) by
\(\exp[(t-1)|\log(u/v)|]\) gives exactly
\[
\frac12\left(\frac{u^{N-3}}{v}
                 +u^{2t-3}v^{t-1}\right)
\le\frac12(u^{-1}+v^{-1}).
\tag{9}
\]
The exchanged case has the identical bound. Its complete short-time
average is the ratio in (5), using both inverse moments in (5).
Dividing by (8) therefore bounds the moment at order \(t-1\)
by that ratio to the power \(N-3\). The identity
\(N-3=3(t-1)\), followed by the concavity of
\(x^{q/(t-1)}\), proves (6). No neighboring source time is dropped,
and no full-transfer inverse beyond the inherited supplier is created.

The exact derivative/ordinary paired-weight ratio is
\[
\sinh E\,\tanh(tE/2).
\tag{10}
\]
Thus (6) also gives the finite actual-current estimate
\[
\frac{G_+}{c_2(t)}
\le
\sinh\!\left[
3\log\left(
 \frac{\|T\|_{\mathrm{kin}}
       \sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
      {\sum_a\|T_{\chi_a}\|_2^2}
\right)\right]
\le\sinh\!\left[3N^3(2240+64\log\beta_N)\right].
\tag{11}
\]
For the first inequality use (6) at order one and
\(\langle e^{-E}\rangle\ge1/\langle e^E\rangle\).
This explicit bound is not a cutoff-uniform bound.

## 3. Actual low and high current tails

Monotonicity of (10), and then (6), give
\[
\boxed{
\frac{[G_+]_{0<E\le E_-}}{c_2(t)}
\le \sinh E_-\,\tanh(tE_-/2),
}
\tag{12}
\]
\[
\boxed{\begin{aligned}
\frac{[G_+]_{E\ge E_+}}{c_2(t)}
\le\min\Big\{&
 \frac14\exp\!\left[
 (N-4)N^3(2240+64\log\beta_N)-(t-3)E_+\right],\\
&
 \frac12\exp\!\left[
 (N-3)N^3(2240+64\log\beta_N)-(t-2)E_+\right]
 \Big\}.
\end{aligned}}
\tag{13}
\]
The second bound uses
\(\sinh E\,\tanh(tE/2)\le e^E/2\) and the order-\(t-1\)
moment in (6).

For the first bound, the complete ordered derivative weight on the
short-time source probability is
\[
\frac14(uv)^{t-3}(u^2-v^2)(u^t-v^t)
\le\frac14e^{-(t-3)|\log(u/v)|}
\]
after exchanging \(u,v\) if needed. Divide its average by (8).
This proves the coefficient one quarter in the first line of (13);
using one half for the full ordered sum would lose a factor two.

For a concrete scale check, the upper boundary
\[
E_+=4N^3(2240+64\log\beta_N)
\]
makes the second line of (13) at most
\[
\frac12\exp\!\left[-(t-5)N^3(2240+64\log\beta_N)\right].
\tag{14}
\]
This is only an accounting threshold for a tail of the full unchanged
spectrum. It is not a change of the regulator, character cutoff,
coupling, mass, or physical source. Its large size also shows why (13)
does not locate a useful positive middle-band fraction.

## 4. Full magnetic band bounds with both orientations

The inherited complete magnetic source square is
\[
\sum_a\widehat{\chi^B_a}^{\,\dagger}\widehat{\chi^B_a}
=
\sum_a\widehat{\chi^B_a}\widehat{\chi^B_a}^{\,\dagger}
\preceq \frac{24N^3}{1+m}I,
\tag{15}
\]
where the hats include the entire spatial sum and full density.
The exact underlying scalar is
\(2\sum_{i<j}F_{ij}^{T}B_m^{-1}F_{ij}\), retaining every spatial
and color cross term. Both coherent orders and all clover leaves remain.

The two row budgets together give, for any union of parts of (2),
\[
\boxed{\begin{aligned}
&\left[-\partial_0^c\langle\chi^B,\chi^B\rangle_t
 \right]_{\mathrm{part}}\\
&\quad\le\frac{12}{1+m}
\sup_{E\in\mathrm{part}}
\frac{e^{-(t-1)E}(1-e^{-2E})(1-e^{-tE})}
     {1+e^{-3tE}}.
\end{aligned}}
\tag{16}
\]
Indeed the paired term is \(r^N/2\) times the numerator in (16).
Rewrite \(r^N=(r^N+s^N)/(1+e^{-NE})\), and sum every unordered
pair with the full budget
\[
\sum_{r>s,a}(r^N+s^N)
|\langle r|\widehat{\chi^B_a}|s\rangle|^2
\le\frac{24N^3}{1+m}Z_N .
\tag{17}
\]
The original factor \(1/(N^3Z_N)\) cancels only here. The denominator
\(1+e^{-3tE}\) in (16) retains the second thermal orientation and
sharpens the earlier one-sided row-budget bound.

For exact optimization of (16), the logarithmic derivative of its
scalar function is
\[
-(t-1)+\frac2{e^{2E}-1}
       +\frac{t}{e^{tE}-1}
       +\frac{3t}{e^{3tE}+1}.
\tag{18}
\]
It is strictly decreasing from \(+\infty\) to \(-(t-1)\), so the
scalar function has a unique maximum. For a lower interval ending
below that maximum, its supremum is its upper-endpoint value; for a
high interval beginning above the maximum, its supremum is its
lower-endpoint value. Otherwise the interval contains the unique
maximum. This identifies the exact band suprema without asserting
anything about the physical transition distribution.

Two fully explicit tail bounds follow:
\[
\boxed{\begin{aligned}
\frac{[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]_{0<E\le E_-}}
 {c_2(t)}
&\le\frac{12tE_-^2}{(1+m)c_2(t)},\\
\frac{[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]_{E\ge E_+}}
 {c_2(t)}
&\le\frac{12e^{-(t-1)E_+}}{(1+m)c_2(t)} .
\end{aligned}}
\tag{19}
\]
For the first, the scalar in (16) equals
\[
\frac{2\sinh E\,\sinh(tE/2)}{\cosh(3tE/2)}
\le tE^2.
\tag{20}
\]
Use \(\sinh z\le z\cosh z\), followed by
\(\cosh E\cosh(tE/2)\le\cosh((t/2+1)E)
\le\cosh(3tE/2)\).
The second line of (19) follows directly from (16).

For the union of the low and high tails, the right side of (16)
uses the **maximum** of their two suprema, not their sum. The same
complete source row budget (17) cannot be spent twice.

## 5. Exact scalar optimization and an improved integrated row bound

At \(t=12\), put \(x=e^{-E}\). Exact rational bisection of the unique
stationary point of
\[
\frac{x^{11}(1-x^2)(1-x^{12})}{1+x^{36}}
\]
gives the rigorous interval
\[
\boxed{
\frac{42973550118824234273955}{10^{24}}
<
\sup_{E>0}\frac{2\sinh E\,\sinh(6E)}{\cosh(18E)}
<
\frac{42973550118824234273956}{10^{24}}.
}
\tag{21}
\]
The companion receipt records the exact dyadic root brackets and all
integer inequalities. These are weight-function values, not evaluated
physical transfer eigenvalues or Haar centers.

For every \(t\ge12\), put \(u=tE/2\) only for this scalar comparison.
The product of \(t\) with (20)'s scalar is
\[
\frac{2t\sinh(2u/t)\sinh u}{\cosh(3u)}.
\]
Since \(\sinh z/z\) increases for \(z>0\), this decreases with \(t\)
at fixed \(u\). Equations (21) and
\[
12\cdot42973550118824234273956
<\frac{13}{25}\,10^{24}
\]
therefore imply
\[
\sup_{E>0}
\frac{e^{-(t-1)E}(1-e^{-2E})(1-e^{-tE})}{1+e^{-3tE}}
<\frac{13}{25t}.
\tag{22}
\]
The actual integrated consequences are
\[
\boxed{\begin{aligned}
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&<\frac{156}{25(1+m)t},\\
A+C&>-\frac{39}{25(1+m)t},\\
\frac{A+C}{c_2(t)}
&>-\frac{303264}{64775\,N\,c_2(t)} .
\end{aligned}}
\tag{23}
\]
The first strictness and complete shifted square use the inherited
strict real derivative Gram. The last line uses \(t=N/3\) and the
original mass cap:
\(117\cdot2592/(25\cdot2591)=303264/64775\).
This improves the previous explicit negative lower bound. It remains
negative at the unchanged actual normalization.

## 6. Complete electric and shifted-source tails, and the missing band lower

On every part of (2), positivity of the full two-source derivative form
and the exact original relations
\(\chi^E=\chi-\chi^B\) and
\(\chi^E+\chi^B/2=\chi-\chi^B/2\) prove
\[
\boxed{\begin{aligned}
\sqrt{\frac{[A]_{\mathrm{part}}}{c_2}}
&\le
\sqrt{\frac{[G_+]_{\mathrm{part}}}{c_2}}
+\sqrt{\frac{[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]_{\mathrm{part}}}{c_2}},\\
\sqrt{\frac{
[-\partial_0^c\langle\chi^E+\chi^B/2,\chi^E+\chi^B/2\rangle_t]_{\mathrm{part}}}{c_2}}
&\le
\sqrt{\frac{[G_+]_{\mathrm{part}}}{c_2}}
+\frac12\sqrt{\frac{
[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]_{\mathrm{part}}}{c_2}} .
\end{aligned}}
\tag{24}
\]
Inserting (12)–(13) and (16)–(19) supplies explicit complete low/high
tail bounds. For the tail union, add the two current bounds but use
the single maximum budget for the magnetic form. These are norms of
the original full electric and shifted marks, including both ordered
boundary pieces and all contacts. The full finite commutator Gram in
the input electric-row theorem is an equivalent realization of these
same positive band forms; no principal-only electric operator occurs.

No positive value of
\[
[-\partial_0^c
\langle\chi^E+\chi^B/2,\chi^E+\chi^B/2\rangle_t]_{E_-<E<E_+}
\]
has been evaluated or bounded below by a positive constant here.
The certified lower bound for a prescribed middle band remains zero.
The inherited strict total Gram alone does not place its nonzero
weight inside that band.

The limitation is quantitative. From the supplied bounds alone the
middle contribution to (4) is bounded below by
\[
-\frac{3}{1+m}
\sup_{E_-<E<E_+}
\frac{e^{-(t-1)E}(1-e^{-2E})(1-e^{-tE})}{1+e^{-3tE}},
\tag{25}
\]
which is negative for a nonempty interval. For the whole spectrum the
stronger statement is (23); at \(N=36\) the corresponding magnetic
quarter budget is at most
\[
\frac{3}{1+m}\,
\frac{42973550118824234273956}{10^{24}}.
\tag{26}
\]
These are the remaining certificate budgets, not a claim that the
physical shifted norm fails to dominate. Tail control has not supplied
the required positive band margin.

On \(P=0\), the original relation
\(\delta/W=(A+C)/G_+\) still uses the complete actual \(c_2\)
normalization in both derivative entries. No numerator endpoint,
determinant margin, original small-ratio sequence, or positive
electric-row separation is certified. No mass, coupling, Pfaffian
polynomial, source, contact, arc, history, Ward rule or ledger entry
is changed. Reviewed score: \(1011/25=40.44\). New credit: zero.

## Verification scope

One primary exact method group checks the two thermal orientations,
the order-\(t-1\) inverse-moment inequality, all full normalization
powers, the scalar stationary-point equation and rational intervals,
the all-\(t\) constant arithmetic, and the complete Gram identities.
It checks admitted odd and even periods and retains all generic source
coefficients. No interacting integral or physical spectral value is
assigned. Six full input copies are matched to their original Git blobs
in the immutable PR238 tree. Distinct reviews are recorded separately.

Signed: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
