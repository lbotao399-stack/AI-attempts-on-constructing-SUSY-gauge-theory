# Signed polynomial trial in the complete thermal derivative Gram

30 November 2026, America/New_York. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro. Coordinator: /root.
Issue 149, task cliff40-15, original Wilson–Majorana B08.3.

Input: PR #239 at dd7e11c123c06a6d04a54d472648f33054741565,
tree 5c256ff2f6a82e277b54bfe3851b45d70871029d.
This result continues the same PR and branch. The original reviewed score
remains \(1011/25=40.44\); \(40.45\) is not established.

## 1. Executed complete trial

For the unchanged family
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\quad
\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2,
\]
the user's shifted mark and the executed trial are
\[
X_a=T_{\chi_a^E}+\frac12T_{\chi_a^B},\qquad
\boxed{H_a=T_{\chi_a^E}+e^{-80N^3}
\left(T^2T_{\chi_a^E}-2TT_{\chi_a^E}T+T_{\chi_a^E}T^2\right).}
\]
The opposite sign was also evaluated. The coefficient is explicit and
mass independent. The inherited bound \(\|T\|_{\rm kin}\le e^{40N^3}\)
gives, for every full transition \(r>s>0\),
\[
0<e^{-80N^3}(r-s)^2\le(1-s/r)^2<1.
\]
No spectral interval is imposed. All equal-momentum state sectors remain;
equal eigenvalues retain their full original contribution to \(c_2\).

The [trial proof](trial/complete_polynomial_trial.md) contracts the complete
two-arc derivative Gram, all ten unordered products of the symmetric
degree-two basis, and all nine products of the squared direction. After
the centered difference the sewn interference coefficients are
\[
\left(\frac12,-1,1,-\frac12\right)
\quad\text{at separations }t-1,t,t+2,t+3.
\]
The squared-direction coefficients are
\[
\left(\frac12,-2,\frac52,0,-\frac52,2,-\frac12\right)
\quad\text{at separations }t-1,\ldots,t+5.
\]
Every term uses the same original transfer, the same mass and
\(\beta_N\), and the original \(N^3Z_N\). The extra two or four
transfer factors belong to the trial; its denominator is never replaced
by a partition at a different temporal length.

## 2. New integrated bounds with the actual current divisor

The complete magnetic middle row budget gives
\[
\boxed{\begin{aligned}
0<&\left\langle T_{\chi^B},
e^{-80N^3}[T,[T,T_{\chi^B}]]\right\rangle_D
\le\frac{648}{1+m}\frac{(t-1)^{t-1}}{(t+2)^{t+2}},\\
0<&\left\|e^{-80N^3}[T,[T,T_{\chi^B}]]\right\|_D^2
\le\frac{75000}{1+m}\frac{(t-1)^{t-1}}{(t+4)^{t+4}} .
\end{aligned}}
\]
The constants are \(24\cdot3^3=648\) and \(24\cdot5^5=75000\),
from the exact maxima of \(x^{t-1}(1-x)^3\) and
\(x^{t-1}(1-x)^5\). Both magnetic row orientations are used once.
The sharper \(N=36\) maxima are enclosed by explicit rational intervals
in the trial proof. They are scalar weight bounds, not evaluated physical
moments.

With the inherited \(A=\|T_{\chi^E}\|_D^2\), the actual normalized
interference satisfies
\[
\frac{\left|\left\langle
e^{-80N^3}[T,[T,T_{\chi^E}]],T_{\chi^B}\right\rangle_D\right|}
{\sqrt{A\,c_2(t)}}
\le
\left[\frac{75000}{(1+m)c_2(t)}
\frac{(t-1)^{t-1}}{(t+4)^{t+4}}\right]^{1/2}.
\]
The same proof supplies the full trial norm:
\[
\begin{aligned}
\frac{\|H\|_D}{\sqrt{c_2(t)}}\le{}&
2\sqrt{\sinh\!\left[3N^3(2240+64\log\beta_N)\right]}\\
&+\left\{\frac1{(1+m)c_2(t)}
\left[\frac{156}{25t}
+1296\frac{(t-1)^{t-1}}{(t+2)^{t+2}}
+75000\frac{(t-1)^{t-1}}{(t+4)^{t+4}}\right]\right\}^{1/2}.
\end{aligned}
\]
Using the inherited \(1/c_2(t)\le N^3e^{2240N^4}\beta_N^{64N^4}\)
on the right gives a completely numerical finite upper envelope.
The left retains the original actual current. This envelope has no
useful positive variational implication.

## 3. Exact signed pairing that remains

Using the original \(C=\langle T_{\chi^E},T_{\chi^B}\rangle_D\),
the requested excess is exactly
\[
\boxed{\begin{aligned}
&2\operatorname{Re}\langle H,X\rangle_D-\|H\|_D^2
-\frac14\|T_{\chi^B}\|_D^2\\
={}&A+C-\frac14\|T_{\chi^B}\|_D^2
+\operatorname{Re}\left\langle
e^{-80N^3}[T,[T,T_{\chi^E}]],T_{\chi^B}\right\rangle_D
-\left\|e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2\\
={}&A+C-\left\|\frac12T_{\chi^B}
-e^{-80N^3}[T,[T,T_{\chi^E}]]\right\|_D^2.
\end{aligned}}
\]
The entire linear electric self-pairing cancels. The opposite trial
reverses only the displayed mixed term. Its sign is not supplied by
the positive magnetic moments:
\[
\begin{aligned}
&\operatorname{Re}\left\langle
e^{-80N^3}[T,[T,T_{\chi^E}]],T_{\chi^B}\right\rangle_D\\
={}&\operatorname{Re}\left\langle
T_\chi,e^{-80N^3}[T,[T,T_{\chi^B}]]\right\rangle_D
-\left\langle
T_{\chi^B},e^{-80N^3}[T,[T,T_{\chi^B}]]\right\rangle_D.
\end{aligned}
\]
The first complete physical pairing has no certified signed lower bound.
The second is strictly positive with the upper bound above. An absolute
bound on the first cannot decide their difference.

The [complete interference proof](interference/complete_filtered_signed_interference.md)
reduces this pairing through the full source and Wilson kernels.
The common coincident contact cancels in the polynomial direction by
\(1-2+1=0\); both surviving ordered transfer commutators remain.
For the original unfiltered trace, that contact still cancels only
after thermal differentiation.

Exact Haar integration by parts retains both endpoint derivative
orders and all four temporal clover leaves. A joint center pairing on
the complete auxiliary history changes four temporal slabs, containing
\(12N^3\) plaquettes. The complete four-separation Pfaffian source
polynomial remains multiplied by
\[
e^{-12\beta_NN^3}\sinh\!\left(\beta_N\sum_{\text{four complete slabs}}x_p\right),
\qquad x_p=\tfrac12\operatorname{tr}_{\mathbf2}U_p,
\]
and by the original Wilson factors of all other plaquettes.
Its correlation remains signed and unevaluated. The unweighted Haar
identity does not assign this physical integral.

An exact scalar-potential shortcut is excluded: commuting endpoint
derivatives would require equality of the two mixed derivatives of
the complete magnetic clover. Their complete flat-tangent defect
has squared norm \(81/4\) at the admitted character
\((2\pi/3,0,2\pi/3)\), and exactly \(9N^3\) after the full
direction, color and momentum contraction. These tangent norms do
not estimate the thermal Gram. They exclude only the specified
smooth scalar multiplication potential identity.

## 4. Separate longitudinal result

The [signed search](signed/complete_polynomial_trial_signed_search.md)
keeps both independent histories, both momenta and all \(\gamma_0\)
weights. The polynomial factor on the second electric history is
\(e^{-80N^3}(\lambda_{r_2}-\lambda_{s_2})^2\).
After the complete-current substitution and history exchange, the
extra term has the weight
\[
e^{-80N^3}\left[
(\lambda_{r_2}-\lambda_{s_2})^2
-(\lambda_{r_1}-\lambda_{s_1})^2\right].
\]
The full displayed two-history contraction in that proof retains
the original thermal factors and the signed \(\gamma_0\) current.
The unweighted equation \(P=0\) does not remove this weighted term.
No actual nonzero value or sign of the term is asserted.

The unchanged same-mass identities remain
\[
\frac{2P}{Z_N^2}
=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2,\qquad
P=0\ \Longrightarrow\ \frac{\delta}{W}=\frac{A+C}{G_+}.
\]
No signed endpoint bracket, determinant margin on the possible-zero
set, or original admissible sequence with
\(N|P/\widehat\delta|\longrightarrow0\) is obtained.
The inherited scalar contact still cancels the bare-mass \(W\) slope.
No stronger condition, fixed endpoint, gap, slope or sign of \(C\)
has been added to acceptance.

## 5. Verification and preservation

| Component | Author | Distinct scope reviewer | New primary groups |
|---|---|---|---:|
| Complete polynomial trial and magnetic moments | /root/current_margin_audit | /root/staple_tensor_extension | 1 |
| Complete signed Haar interference and scalar-potential obstruction | /root/staple_tensor_extension | /root/signed_acceptance | 1 |
| Independent-history signed search | /root/signed_acceptance | /root/current_margin_audit | 0 |

The coordinator's separately implemented interference checker discloses
the coordinator's contributions. It is not represented as an
author-independent analytic review. All reviews are internal AI reviews.
The five read-only replays consist of two author verifiers and three
independent calculation checkers; they add no further primary groups.
There are zero new diagnostic method groups.

The aggregate provenance binds 15 complete original copies and seven
inherited references, covering 17 original paths and 16 original blobs.
All 4,466 inherited non-discussion leaves are preserved. Discussion is
append-only after its 477,886-byte input prefix. The dedicated workflow,
the unchanged current-main research-index generator, and its full-tree
generated index are the only new files outside this packet.

The full Pfaffian polynomials and singular charts, both electric pieces,
every magnetic and source coefficient, Wilson/density/cubic contacts,
both arcs, independent histories, original coupling and actual
\(c_2\) normalization remain. Direct Ward PR #227, the canonical
ledger, acceptance clauses and route scores remain unchanged.

The [acceptance review](acceptance/acceptance_review.md) records the
unchanged physical requirements. The read-only entry point is
[verify_packet.py](verify_packet.py) with its replay option.
The exact-byte inventory is [verification_manifest.json](verification_manifest.json).
The completed algebraic reductions receive zero new completion credit.
