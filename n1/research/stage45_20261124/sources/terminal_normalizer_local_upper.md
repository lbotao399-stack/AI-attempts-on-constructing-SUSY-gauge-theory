# Terminal normalization with an upper bound only near the flat set

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, source subagent /root/quartic.
The coordinating agent proposed this extension of the preceding
normalizer theorem. Parent: Issue 72. Separate AI review is required.

The global upper action comparison in
[terminal_reference_normalization.md](terminal_reference_normalization.md)
can be replaced by an upper comparison on one fixed neighborhood of
the complete flat holonomy set. The global lower comparison and the
entire scalar action outside that neighborhood remain. The fermion
operator, mass interval and complete physical Pfaffian are exactly
those of that theorem.

## 1. Actual weaker scalar hypotheses

Keep the fixed terminal torus, its volume \(V\), its largest period
\(L\), \(n=6V\), and the complete independent Haar coordinates of
the preceding proof. The same tree gauge leaves four winding
holonomies and \(3V-3\) residual link coordinates. Its energy
\(E\) is the sum of all their residual chord squares and the
six pairwise holonomy commutator squares. In particular
\[
0\le E\le E_{\max}:=4(3V-3)+24=12V+12.
\tag{1}
\]
No coordinate or holonomy hemisphere is omitted.

Suppose the finite real gauge-invariant scalar reference satisfies,
uniformly in its depth,
\[
\begin{split}
S_j(U)&\ge c_g S_W(U)
                 &&\text{for every compact field},\\
S_j(U)&\le C_{\rm good} S_W(U)
                 &&\text{whenever }E(U)\le e_{\rm good},
\end{split}
\tag{2}
\]
where \(c_g,C_{\rm good},e_{\rm good}\) are fixed and positive.
The exact action \(S_j\) is retained on the entire compact cycle.
The second line of (2) is a hypothesis on its values, not a
restriction of the integration domain.

This neighborhood includes all commuting flat holonomies,
since they have \(E=0\). An upper comparison only near the
identity connection would be a different premise and would
not establish (2). The proposed application is to a classical
scalar reference; the full interacting scalar remainder remains
a separate factor unless its own hypotheses are proved.

The two geometric comparisons already proved in the complete
tree coordinates imply
\[
S_j(U)\ge aE(U),\qquad
S_j(U)\le BE(U)\quad(E(U)\le e_{\rm good}),
\tag{3}
\]
with the same explicit lower constant and the new local upper
constant
\[
a=\frac{2c_g}{(27V+6)L^4},
\qquad B=60C_{\rm good}V.
\tag{4}
\]
These follow from
\(E\le(27V+6)L^4 S_W/2\) and \(S_W\le60VE\).

## 2. A contraction whose whole image lies in the controlled set

Use precisely the real Haar contraction from the original proof:
each residual link moves radially toward the identity, and
each winding holonomy moves toward its nearest center element.
Both center hemispheres remain. For a contraction parameter \(u\)
between zero and one quarter, its map satisfies
\[
E(F_uU)\le\frac{\pi^2u^2}{4}E(U),
\qquad
d(F_uU)\ge u^d\,dU,
\qquad d=9V+3.
\tag{5}
\]
The last statement is the exact Jacobian lower bound on the
independent Haar coordinates. Gauge-orbit factors still integrate
to one. Cut-locus boundaries have zero Haar measure.

Choose
\[
\begin{split}
u_{\rm good}
 &=\min\left\{\frac14,\frac2\pi
                   \sqrt{\frac{e_{\rm good}}{E_{\max}}}\right\},\\
t&=\min\left\{u_{\rm good},\frac2\pi\sqrt{\frac aB}\right\},\\
s&=\min\left\{u_{\rm good},\frac2\pi\sqrt{\frac a{2B}}\right\}.
\end{split}
\tag{6}
\]
All three are strictly positive and independent of the starting
depth. Every field in the image of any of these maps satisfies
\(E\le e_{\rm good}\), by (1) and (5). Thus the only use of
the upper action bound occurs where it has actually been assumed.
Equations (3)--(6) prove, for every original compact field,
\[
S_j(F_tU)\le S_j(U),\qquad
S_j(F_sU)\le S_j(U)/2.
\tag{7}
\]
The second estimate retains the exact original action in its
right-hand side, even outside the upper-control set.

## 3. Holonomy probability and complete error moment

Let \(Z_{\rm gauge}(g)=\int e^{-S_j/g^2}\,dU\), with normalized
Haar measure, and use its positive normalized law. Since
\(t\le1/4\), the temporal holonomy in the image of \(F_t\)
has angle at most \(\pi/8\) from one of the two center elements.
Changing variables using (5) and the first inequality in (7)
gives the same depth-independent event bound as before:
\[
\mathbb P_{S_j,g}
 \{\text{temporal holonomy within }\pi/8
                       \text{ of either center}\}
\ge t^d.
\tag{8}
\]
The full measure, not a separately normalized neighborhood
measure, appears in (8).

The second inequality in (7) gives
\[
Z_{\rm gauge}(g)
\ge s^d Z_{\rm gauge}(\sqrt2\,g).
\tag{9}
\]
For every nonnegative \(E\),
\[
E^{1/4}e^{-aE/(2g^2)}
\le\left(\frac{g^2}{2ea}\right)^{1/4}.
\]
Using the global lower comparison in (3), then (9), proves
\[
\mathbb E_{S_j,g}E^{1/4}
\le s^{-d}\left(\frac{g^2}{2ea}\right)^{1/4}.
\tag{10}
\]
No upper estimate of the action outside the set in (2) is
used in either (8) or (10).
The auxiliary coupling change in (9) holds the same scalar
function \(S_j\) fixed. If that function also carries physical
coupling parameters, those parameters are not changed in
this comparison.

## 4. Signed physical reference normalizer

Keep the complete fermion constants of the original proof:
\(M\), \(p_{\rm flat}\), and \(H_{\rm Pf}\). They bound the
whole repeated covariant Majorana family, its repaired flat
Pfaffian and its full cofactor difference. In particular that
proof's pointwise estimate is unchanged:
\[
\frac{\operatorname{Pf}[C(D_j^{\rm cov}(U)+m)]}
     {\operatorname{Pf}C}
\ge p_{\rm flat}\,\mathbf 1_{\rm temporal\ event}
                         -H_{\rm Pf}E^{1/4}.
\tag{11}
\]
It includes every compact field, all physical zeros and the
entire negative rough contribution. The mass interval stays
the stated \(|m|\le1/(54N_0^2)\).

Use the modified values of \(t,s\) in
\[
\begin{split}
g_*&=\sqrt{2ea}
 \left[\frac{p_{\rm flat}(ts)^d}{2H_{\rm Pf}}\right]^2,\\
z&=\frac12p_{\rm flat}t^d.
\end{split}
\tag{12}
\]
For \(0<g\le g_*\), equations (8), (10) and (11) give
\[
\boxed{\quad
Z_{\rm ref}/Z_{\rm gauge}\ge z>0.
\quad}
\tag{13}
\]
This is the same physical-reference normalization conclusion
under the strictly weaker scalar assumptions (2).

## 5. The complete terminal source interface still has an explicit bound

The normalized gauge expectation used in the all-degree source
argument needs no global upper action bound. Its complementary
Pfaffian estimate and the exact small-density condition in
[complete_terminal_source_interface.md](complete_terminal_source_interface.md)
therefore remain valid, with the new \(z\) in (12).
All source coefficients, saturation and contact translations
remain exactly as in that interface.

For its pointwise C10 conversion, replace the old global
upper-action estimate for \(Z_{\rm gauge}^{-1}\) by a proved
neighborhood estimate. The image of \(F_{u_{\rm good}}\) has
Haar measure at least \(u_{\rm good}^d\), and its action is
at most \(B\pi^2u_{\rm good}^2E_{\max}/4\). Hence
\[
Z_{\rm gauge}(g)\ge
u_{\rm good}^d
\exp\left[-\frac{B\pi^2u_{\rm good}^2E_{\max}}{4g^2}\right].
\tag{14}
\]
This uses the same full gauge measure as (13).

In the notation and complete norm of the source interface,
if its entire interaction has radius-two norm \(v_2\), its
whole external source factor has norm \(B_2\), and its
interacting normalization test is satisfied, its displayed
C10 estimate can consequently be replaced by
\[
\boxed{\quad
\|\rho_j/Z_{\rm phys}\|_{2,\eta}
\le
\frac{2^{n+1}B_2}{z\,u_{\rm good}^{d}}
\exp\left[
4n(M+2)+v_2+
\frac{B\pi^2u_{\rm good}^2E_{\max}}{4g^2}
+\frac{32V}{g_{\rm last}^2}
\right].
\quad}
\tag{15}
\]
Here the final-kernel lower bound for the actual scalar
reference marginal is exactly the one used in that interface;
it is not substituted for the holonomy estimate (8).
For its source-induced enlarged exterior radius, replace
\(4n(M+2)\) by the already stated radius-squared expression.
The full translated source density is still required.

## 6. Application boundary

The existing canonical positive references satisfy stronger
global comparisons, so this result also applies to them.
For an actual generated variational reference, one must prove
the global lower bound and the uniform upper comparison (2)
near every flat holonomy, with depth-independent constants.
This note supplies neither that application nor membership
of its complete interacting scalar/source remainder.

All constants are uniform in free-family depth at the fixed
terminal geometry. They can depend on that finite physical
volume. No thermodynamic bound, critical trajectory,
physical source-renormalization theorem, or new C14/C15
completion is inferred.
