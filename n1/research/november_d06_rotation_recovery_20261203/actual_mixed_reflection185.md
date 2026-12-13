# R185: an exact same-energy cancellation in the full reflection-matched temporal E14 channel

D06 / Issue #300, evidence PR #303, original Wilson–Majorana.
Operator Renko6626, native ChatGPT Astra. Donor head
20b2d78bf9e0843c18ed8af5b04f44f262546ae2, observed main
75505b985dff51c164909d695e35051282bc64b1, frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2.
This is a bounded fixed-roster subchannel, not a resolution
of the R183 unprojected Hodge-bracket mixed band.

**Result.** For the original full centered-clover E14 displacement
in the **time direction** \(\nu=0\), take a real time-reflection-even
fixed local profile and real gauge-only scalar readers matched to
time reflection as described below. The genuine \(H^3\) mixed
two-reader statistic, with the two exact gauge-motion contacts
retained, has a vanishing same-energy contribution in each
constituent two-strip covariance. In the separated part its
signed mixed spectral blocks are antisymmetric under exchanging
the two transfer eigenvalues; any symmetric log-gap cut obeys
the same selection. Consequently the static time sum with an
even rigid time detector vanishes, with actual overlap contacts
kept. This assertion does **not** say that the individual
positive self-reflected scalar squares vanish (R184 proves the
contrary). Nor does it control the generic R183 row, which has
\(\nu\) spatial and emitted hop \(\mu=0\). The two indices are
not interchangeable.

## 1. Reality of the actual two-gap energy blocks

Use the original spatially periodic, temporally AP Majorana
thermal trace, not a Pfaffian modulus or a trace with parity.
Fix finite spatial regulator, real \(m>-1\) and \(\beta>0\);
let \(T\) be the canonical positive trace-class injective transfer.
For two disjoint, fixed, bounded-width **real gauge-only** intervals
in their actual ordered slots, pad both to the same width \(s\).
The gauge insertion operators \(U,V\) are bounded, independent
of the two intervening unmarked gaps \(a,b\) and the period
\(N=2s+a+b\). These exact transfer identities are the
[original canonical source construction][transfer] and the
[interval/crossing adjoint][two], not a uniform limiting theorem.
In particular one can take both independent nonnegative gap
integers arbitrarily large keeping the spatial box and the source
polynomials fixed; the rectangular original AP/P formulation
is [here][rect]. Every normalized value
\(\operatorname{Tr}(T^b U T^a V)/\operatorname{Tr}T^N\)
is real: it is the original real signed integral of two real
gauge polynomials, in their actual order, with the AP seam
outside the marked intervals.

Let \(C_{\lambda\eta}=\operatorname{Tr}(P_\lambda U P_\eta V)\)
for eigenprojectors of \(T\). First use the **uncentered** operators.
For integers \(a_0,b_0\ge1\) the measure
\[
    \sum_{\lambda,\eta}\lambda^{b_0}\eta^{a_0}
       C_{\lambda\eta}\,\delta_{(\lambda,\eta)}
\]
has finite total variation: apply matrix-element Cauchy–Schwarz
to the two bounded insertions with the \(T\)-weights split in half,
using \(\operatorname{Tr}T^{a_0},\operatorname{Tr}T^{b_0}<\infty\).
Its imaginary part integrates all monomials to zero by the
independent integers \(a,b\). On the compact real spectral square,
polynomials are dense in continuous functions, so the imaginary
part of this finite measure is zero. Every atom here has
\(\lambda,\eta>0\). This proves real \(C_{\lambda\eta}\) block by
block, including for repeated eigenvalues; it does not require
asserting a real-entry Fock representation. It would not follow from
reality at the finitely many separations of a *single* \(N\) alone.
The same argument with one variable gives real block traces
\(\operatorname{Tr}(P_\lambda U)\) for a real interval.

Now center at the **chosen** \(N\): \(A=U-\langle U\rangle_N T^s\),
\(B=V-\langle V\rangle_N T^s\). Block reality persists, since the
means are real and cross terms with \(T^s\) are diagonal and
real by the one-variable result. If the actual interval adjoints
give \(U^\dagger=-U\), \(V^\dagger=V\), then the one-strip odd
mean is zero (real and purely imaginary); hence \(A^\dagger=-A\)
and \(B^\dagger=B\). From the actual adjoint and trace order,
\[
 C^c_{\lambda\eta}
 =\operatorname{Tr}(P_\lambda A P_\eta B)
 =-\overline{\operatorname{Tr}(P_\eta A P_\lambda B)}
 =-C^c_{\eta\lambda}.                                              \tag{1}
\]
In particular \(C^c_{\lambda\lambda}=0\); this is the mixed
trace in the *whole* degenerate block, not a basis-dependent
diagonal assertion. Reversing which interval is odd is equivalent.

## 2. The actual original temporal-displacement Ward and contacts

For the literal [E14 Eq. (4) and Wilson §9][e14], the output
link index is \(\mu\), the displacement is \(\nu\).
Set \(\nu=0\), so all nonzero output links are spatial.
Time reversal \(\theta:t\mapsto c-t\) through the midplane
of the emitter's strip exchanges the positive and negative
temporal leaves of the full centered four-clover. There is
one reflected index in \(F_{0j}\), giving a minus sign;
the spatial output link is not reversed. The two endpoint
terms for the reflected even profile transform together, hence
\(Y_{\epsilon,0}\) is reflection odd as a derivation.
This is for the full original four-clover, not the individually
anchored \(W_{\rm br}\) or \(Q_0 C\) piece.

The original Wilson gauge action and Haar measure are invariant.
For the signed fermion integral one can use the Euclidean
spin representative \(S=i\gamma_5\gamma_0\): it satisfies
\(S^2=I\), \(S\gamma_0S^{-1}=-\gamma_0\),
\(S\gamma_jS^{-1}=\gamma_j\), \(S^\top C S=C\), \(\det S=1\).
The charge relation follows from the transpose relation for
each \(\gamma_\mu\), and \(\gamma_5\) changes sign under
conjugation by \(S\). The spinor site reflection permutes even
Majorana site blocks. Any AP seam representative is restored
by site signs of determinant \(+1\) on a Majorana site block.
This keeps the original signed Pfaffian, not only its absolute
value. The spatial-P conditions are untouched. Thus the exact
gauge-only scalar
\[
       O_\epsilon=\operatorname{Tr}(H^3Y_{\epsilon,0}H)
                  =\tfrac14Y_{\epsilon,0}\operatorname{Tr}H^4
\]
is odd since \(\operatorname{Tr}H^4\) is even: \(H\) gets one
extra sign from \(\gamma_5\) under spin reflection, invisible
in the fourth power. Equivalently the original nonwinding
four-hop scalar identity gives the same parity. It is a real
fixed-roster local polynomial for a fixed local profile. Its
one interval \(U\) has \(U^\dagger=-U\) by the canonical
reflected adjoint of real gauge intervals (reverse all slices,
including genuine temporal link reversal and edge ordering).
No fermionic source parity or reality assertion for isolated
arbitrary Grassmann blocks is used to get (1).

For the application choose \(F_1,F_2\) real fixed gauge scalars
whose *respective interval geometry* is reflection even. For
example use scalar readers on one common central time slice in
the reader strip, with arbitrary spatial separation, and a fixed
reflection-matched emitter profile. Or put one reader in the
emitter strip on its reflection center and one in the other
strip. Use symmetric padding to a common width (restrict the
midplane parity if necessary). Then in the exact cumulant
regrouping
\(\kappa(U,V,W)=\operatorname{Cov}(UV,W)-\langle U\rangle
 \operatorname{Cov}(V,W)-\langle V\rangle\operatorname{Cov}(U,W)\)
for the two co-moving slots \(U,V\), precisely one group of
each nonzero term is odd. If an odd subgroup appears in a
separate mean, that mean vanishes. Product insertion uses
the actual scalar polynomial in the interval, not the product
of two independently ordered transfer kernels at coincidence.
Both original contacts
\[
   \operatorname{Cov}(Y_{\epsilon,0}F_1,F_2)
    +\operatorname{Cov}(F_1,Y_{\epsilon,0}F_2)
\]
are kept. If a reader is separated from every active output link
the corresponding differentiated reader is exactly zero; if
it shares the fixed emitter strip then \(Y_{\epsilon,0}F_i\)
is odd by the derivation law, so its genuine two-strip covariance
also satisfies (1). Multiply the contacts by the same \(8/\beta\)
as in the H³ force identity if taking the contact-subtracted
statistic. Near overlap, use the exact finite ordered observable
with its contacts, rather than splice an artificial transfer
insertion. For a reflection-compatible rigid time run, \(\theta\)
pairs the overlap positions of opposite orientation and exact
coincidence contributes zero to the odd sum. All these parity
arguments are within this specified geometry, not for arbitrary
reader placement or physical profiles.

## 3. What the matched near-zero band does and does not cost

For a symmetric log-gap filter (depending only on \(|x|\)),
pair \(\lambda>\eta\) with \(\eta<\lambda\) at fixed \(N\)
using (1), put \(u=|\log(\lambda/\eta)|\), and anchor the
weight \(\lambda^{a+b}/Z_N\) on the larger eigenvalue.
The actual mixed covariance in its filtered separated arc has
kernel
\[
 e^{-a u}-e^{-b u},\qquad a+b=N-2s=L .
\]
For the real signed anchored measure this is an exact odd
kernel, not a lower bound by the mass of a positive square.
Its pointwise absolute weight is bounded by
\[
 e^{-\min(a,b)u}\min(1,|a-b|u).
\]
Thus the same-energy term vanishes exactly. For \(0<u\le1\),
any \(p\ge0\) whole separated arc weighted absolute sum is
bounded pairwise by
\[
 C_p\,\min((1+L)^{p+1},u^{-p-1})\,\min(1,Lu).
\]
This follows from the pointwise inequality, counting at most
two points per distance and comparing the weighted discrete
geometric sum with its exponential integral. A supported
reflection-even time detector on the whole padded arc
kills this band exactly; with the actual overlap outputs,
the unfiltered reflection-even sum is likewise zero.
The factor \(Lu\) helps when \(u\ll L^{-1}\), but gives no
small constant at \(u\asymp L^{-1}\). It does not supply a
uniform actual low-band estimate for generic non-even
detectors, the raw fixed Hodge solver, or the physical
angular/source limit. [The exact reanchoring defect](anchored_cube_orientation185.md)
also forbids treating the stored raw \(W_{\rm br}\) as an
automatic unsigned-permutation tensor.

[e14]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/75505b985dff51c164909d695e35051282bc64b1/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4054ddf993dc4f64fbb61862113b0a1877ed64b1/n1/research/november_majorana_transfer_20261201/signed_pressure_dec12_inputs/source_transfer_theorem.md
[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c/n1/research/joint65_20261211/wilson_two_interval_limit_dec12.md
[rect]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4054ddf993dc4f64fbb61862113b0a1877ed64b1/n1/research/november_majorana_transfer_20261201/wilson_signed_pressure_dec12.md
