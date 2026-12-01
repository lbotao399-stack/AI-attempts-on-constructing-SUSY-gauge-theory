# A localized adaptive soft-lift cost in the actual signed transfer

Use the original AP adjoint Wilson–Majorana law at \(m=-a<0\),
\(0<a\le1/2592\), retaining the original fixed gauge action.
The all-field prior comparison costs \(O(N^4a^{5/2}+Na)\) in
\(\log(Z_{\rm abs}/Z)\). This supplement derives a **support-costed**
same-denominator mass lift, applicable to a proposed source tube,
and a volume-free variation estimate for its one-slice spectral
statistic. It does not establish the numerical-range gate on
the remaining interacting near-pole ensemble.

## 1. Adaptive spatial localization with heat-diagonal cost

On each spatial slice write \(W_s\) for the original spinless
adjoint covariant Wilson half-Laplacian and let
\(U_s=(a-W_s)_+\). For a set of spatial vertices \(B_s\)
(taken scalar on color and spin), set
\[
 V_{B_s}=2 U_s^{1/2}\mathbf1_{B_s}U_s^{1/2}.
\]
This is a positive same-slice spin-scalar mass, not in general a
coordinate-supported matrix. Its mass cost is counted by the
support of its *projection in this factorization*. A randomized
or gauge-dependent \(B_s\) is allowed if it is a measurable
same-slice gauge-equivariant choice and has a specified
fieldwise cardinal bound. No union over sets occurs in its
canonical transfer. The operator is real in the original
adjoint coordinates, so it preserves the charge-Pfaffian and
Gauss conventions.

For every actual gauge field the spatial heat diagonal estimate
gives
\[
 \operatorname{tr}_{\rm color}\big(\mathbf1_{[0,a]}(W_s)\big)_{xx}
           \le C(a^{3/2}+N^{-3}) .
\]
Indeed use the spectral projection bound by \(e\,e^{-W_s/a}\)
and its covariant walk domination by the scalar diagonal.
Thus
\[
 \operatorname{Tr}_{s,\rm color} V_{B_s}
   =2\sum_{x\in B_s}\operatorname{tr}_{\rm color}(U_s)_{xx}
   \le C|B_s|(a^{5/2}+aN^{-3}).
\]
The full canonical one-particle operator includes two spin
copies. Since \(B=(1-a)I+W_s\succeq \alpha I\), the
positive slice mass perturbation, including its entire
coherent exterior factor, obeys
\[
 L_s\preceq L_{B_s}\preceq e^{c_s}L_s,\qquad
 c_s\le C\,|B_s|_{\max}(a^{5/2}+aN^{-3}).
\]
This remains true if \(B\) does not commute with \(V_{B_s}\):
use the positive congruence
\(I+B^{-1/2}V_{B_s}B^{-1/2}\), and bound the product of
its eigenvalues by
\(\exp[\operatorname{Tr}(B^{-1/2}V_{B_s}B^{-1/2})]\).
Complementary occupation followed by the unchanged pure
pair congruence gives the displayed full-Fock order.

Allow a prescribed schedule of such source boxes or an adaptive
same-slice rule contained in them. The actual lifted AP trace is
the trace of the ordered product of these positive slice operators.
Without an assumption of positivity of a general time-dependent
operator product, ordinary Schatten Hölder and eigenvalue min–max
give the rigorous **upper** comparison
\[
 \frac{|Z_{\mathrm{loc}}|}{Z_m}
  \le \exp\!\left[C(a^{5/2}+aN^{-3})
                    \sum_{\mathrm{changed}\ s}|B_s|_{\max}\right].
\]
Indeed use the \(N\)th Schatten norm of each slice and the
original unchanged \(\|L\|_N=Z_m^{1/N}\). A reflection-paired
box schedule with cuts placed at the native midlinks yields a
nonnegative Hilbert–Schmidt squared trace, but this is not
needed for the upper bound or asserted for arbitrary unpaired
schedules. In particular the exponential penalty for modifying
only a fixed two-root tube is its space-time support count,
not the full \(N^4\). This assertion about normalized
partitions needs no probability estimate and no \(|p|/Z\).

## 2. The actual sign gate and complement in that comparison

Let \(V_{\rm loc}\) be the full spin-scalar time-diagonal mass above.
On a gauge event \(\mathcal A\) assume the exact original form
gate
\[
                  \operatorname{Re}D_m\succeq-\tfrac12 V_{\rm loc}.
\]
Then \(|p_m|\le p_{\mathrm{loc}}\) on \(\mathcal A\).
To see this, add \(\epsilon I\) to the fine kernel, eliminate
the positive complement of the real range of \(V_{\rm loc}\)
and use the harmonic extension identity. The resulting Schur
obeys the same lower bound by \(-V/2\), with V strictly
positive on its range. Congruence by \(V^{-1/2}\), where V is
restricted to that range, turns the lift into addition of \(I\)
to a matrix with real part at least \(-I/2\). Squared singular
min–max gives the modulus comparison there. The lifted
full real part is positive under the regulator. Restore its
positive orientation and take the continuous \(\epsilon\to0\)
limit; gauge-dependent moving bases were used only pointwise.

Hence one has the exact conditional-mass comparison **with
the original global denominator**
\[
 Z_m^{-1}\int_{\mathcal A}|p_m|e^{-S_W}
 \le \exp\!\left[C(a^{5/2}+aN^{-3})\sum_s|B_s|_{\max}\right]
      +Z_m^{-1}\int_{\mathcal A^c}(-p_{\mathrm{loc}})_+e^{-S_W}.
\]
The last term cannot be inferred small from positive transfer
of the lifted schedule. Also the global form gate is strong:
the original flat AP-cancelled charged field has a normalized
extended zero-kinetic vector with
\(\langle v,\operatorname{Re}D_m v\rangle=-a\). On that
vector \(U_s^{1/2}\) is exactly \(\sqrt a\), so
\(\langle v,V_{\rm loc}v\rangle=2a(\sum_s |B_s|)/N^4\).
Consequently no proper support schedule cures **all**
actual gauge fields by this form gate. The gate/complement
must be translated into an actual rooted conditioned statement
to estimate a two-box signed amplitude. The equality of the
fast orientations and the Ward/source Schur identities do
not imply that translation.

## 3. A sharper deterministic influence bound for the soft statistic

For the global adaptive soft comparison write its one-slice cost as
\[
 \Xi=2\,\operatorname{Tr}_{s,\rm color} f_a(W_s),\qquad
 f_a(\lambda)=
 \log\!\left(1+\frac{2(a-\lambda)_+}{1-a+\lambda}\right).
\]
For any unit fundamental-link generator on an edge e,
at differentiability points
\[
 |X_e\Xi|\le C(a^{3/2}+N^{-3}),\qquad
 \sum_{e,\nu}|X_{e,\nu}\Xi|^2
 \le C N^3 a\,(a^{3/2}+N^{-3})^2 .
\]
Here \(\nu\) ranges over the three colors. Approximate the kink
by smooth functions with derivatives bounded and supported
in \([0,2a]\), then pass by uniform explicit trace derivative
bounds; the first inequality gives the same global local
log-Lipschitz bound along link geodesics. For detail let
\(P=\mathbf1_{[0,2a]}(W_s)\), \(Q_e=E_x-U_eE_y\) with
\(W_s=\frac12\sum_e Q_e^\dagger Q_e\), and \(F=f_a'(W_s)\).
The original link derivative is
\(\tfrac12(\dot Q_e^\dagger Q_e+Q_e^\dagger\dot Q_e)\)
with \(\dot Q_e=-\dot U_e E_y\).
Cyclicity and Cauchy–Schwarz directly bound its trace
against F by \(C\|E_yP\|_2\|Q_eP\|_2\).
The heat-diagonal bound controls the first factor,
\(\|Q_eP\|_2\le\|E_xP\|_2+\|E_yP\|_2\) controls the
individual derivative, and
\(\sum_e\|Q_eP\|_2^2=2\operatorname{Tr}(PW_s)
\le4a\,\operatorname{rank}P\) gives the squared sum.
At the near-pole \(a=b/\beta\) the squared influence is
\(O(N^3\beta^{-4})\), smaller than naively summing the
individual derivative bound, which costs \(O(N^3\beta^{-3})\).

This identifies a deterministic local statistic for a physical
weighted deviation analysis of \(\omega_{\mathrm{sp}}(e^{N\Xi})\);
a concentration law or entropy with useful strength in the
same-mass signed marginal is not proved by a gradient bound
alone. In particular applying a hypothetical independent-link
Poincaré inequality to it is not justified, nor would a
variance bound by itself control that moment at \(N\)-tilt.
No change to the global near-pole signed ratio or score is claimed.

## 4. Actual one- and two-slice comparisons with tilt 1 or 2, not N

The bound need not spend the global \(e^{N\Xi}\) moment for one
or two modified slices. Write \(A_s\) for the original
spatial gauge/Fock multiplication and let \(A_{U_i}\) be its
specified local soft change. With the existing spatial
transfer \(T=A^{1/2}KA^{1/2}\) define
\[
 X_i=A^{-1/2}A_{U_i}A^{-1/2},\qquad
 s_i(U)=2\operatorname{Tr}_{\rm space,color}
      \log(I+B^{-1/2}V_{B_i}B^{-1/2}).
\]
Use the relative form if A has no bounded inverse globally.
Each \(X_i\) is gauge/Fock multiplication, positive, and
\(I\preceq X_i\preceq e^{s_i(U)}I\) by the exact occupation
comparison (two canonical spin copies). The scalar \(s_i(U)\)
commutes with \(X_i\) in this actual frame. At a single selected
slice the original normalized lifted partition is exactly
\[
 Z_{U_1}/Z_m=\omega_T(X_1)\le\omega_T(e^{s_1}),
 \qquad \omega_T(Y)=\operatorname{Tr}(T^NY)/Z_m.
\]
Indeed split every original kinetic link as in the spatial
transfer, and the relative slice density appears between its
unchanged positive halves. This is a first tilt in the actual
positive equal-time marginal, rather than \(N\)th tilt from a
static deformation repeated on every slice.

For two selected slices at separation \(0<j<N\), the exact
ratio is \(\operatorname{Tr}(T^{N-j}X_1T^jX_2)/Z_m\).
It can be written as a positive paired Hilbert norm for an exact
reflected schedule with the same \(X_1=X_2\); for two different
marks at unequal gaps no positivity of this product is assumed.
In a true transfer eigenbasis, Cauchy–Schwarz on the two
full matrices with weights \(\lambda_r^{N-j}\lambda_s^j\)
and the arithmetic bound
\(\lambda_r^{N-j}\lambda_s^j
\le(1-j/N)\lambda_r^N+(j/N)\lambda_s^N\)
give the sharper actual estimate
\[
 |Z_{U_1,U_2}|/Z_m
 \le \sqrt{\omega_T(X_1^2)\,\omega_T(X_2^2)}
 \le \sqrt{\omega_T(e^{2s_1})\,\omega_T(e^{2s_2})}.
\]
Both thermal intervals, the Gauss projection and AP trace
are kept. The bound is uniform in their separation and does
not compare powers of noncommuting positive matrices.
Only the last step uses equal-time scalar multiplication,
so there is no inference \(X_1\) commutes with \(X_2\), and
no claim that higher multi-time moments admit this same
degree without a proof. Together with the exact sign gate
and complement in Section 2 this gives a low-tilt supplier
for a **two-face** local mass comparison if the actual
rooted sign-complement can be controlled. It cannot be applied
to the entire volume by treating a many-slice source word
as a single multiplication.

## 5. Actual signed stability of bounded marked words, not only the partition

Write \(\Delta_s=L_{B_s}-L\) on each modified *unmarked* original
slice. The actual Loewner comparison gives
\(0\preceq\Delta_s\preceq(e^{c_s}-1)L\). Expand the finite scheduled
trace in these differences **after taking the signed physical trace
definition**, not a gauge absolute value. For any nonempty
subset of replaced slices, trace Hölder and positive min–max give
an upper bound \(Z_m\prod_s(e^{c_s}-1)\) for its absolute trace.
Consequently the true normalized difference obeys
\[
 \left|\frac{Z_{\rm loc}}{Z_m}-1\right|
 \le e^{\sum_sc_s}-1 .
\]
This covers even unpaired schedules as a modulus.

More generally insert a fixed number of unchanged bounded
relative canonical source maps \(O_i\) at their original
cuts, retaining their spin, Euclidean order and orientations.
Assume all differences are on unmarked slices and that the
already derived exact insertion map is the same \(O_i\) in
both histories (or explicitly handle its differences as extra
summands). Cohomological or coefficient-level source identities
do not by themselves prove this assumption for an electric
generator. Every term still has the same \(N\) powers of the
ordinary transfer split to their stated cuts, while each
\(O_i\) is a factor with bounded operator norm in trace Hölder.
For the *same* physical denominator, the difference of the
two complete marked amplitudes is then bounded by
\[
  \left(\prod_i\|O_i\|\right)(e^{\sum_sc_s}-1).
\]
This gives unconditional signed stability at fixed-support
bounded root marks under a soft local mass variation, in
particular \(O((a^{5/2}+a/N^3)\sum |B_s|)\) for a small total
support cost. It is not a bound on the arbitrary unbounded
electric half-norm or on the absolute local-gate complement
in Section 2.
