# Independent review of the intrinsic-domain noninclusion

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Author reviewed: the distinct curved_scalar agent.
Task stage41-physical-20261125, Issue107 under Issue104.
Scientific input: e381edb5441c9ff0dd4d900a9e31cf32453f075a.
Publication parent: c07f0fe5eb3d2a9029e6c3fa2d4a5cfa141ec824,
the independently reviewed PR108 merge.

**Accept the exact background-domain counterexample, with both original
slots retained.** It rules out the asserted covering by shrinking flat
charts. It does not establish any statement that the displayed field
belongs to the actual stationary-output graph, and it does not complete
C15. This is a distinct internal AI mathematical review, not external
human refereeing or formal proof certification.

## 1. Frozen files and original input constants

| File | SHA-256 |
|---|---|
| [intrinsic_flat_tube_noninclusion.md](intrinsic_flat_tube_noninclusion.md) | a4f17bf4f1ded5630b877f94d4d9840a54bb515c468b9444b1ea4ee26671fa5e |
| [verify_intrinsic_flat_tube.py](verify_intrinsic_flat_tube.py) | 60cdd3239881a10e89d2b99f171d858fbc74a450a76d00157289e264d7a3e20d |
| [intrinsic_flat_tube_certificate.json](intrinsic_flat_tube_certificate.json) | 7d14866e2f99998ae95edcefd724be0e8c17265fd2e49b6ad801851c9ebe5040 |

I read the new proof in full and independently checked its matrix,
radius, gauge and coupling calculations. I also inspected the actual
input definition, rather than assuming that the intrinsic threshold
stays fixed as the coupling changes.

At the scientific input commit, the complete compact-component source,
blob 48ebb8f7a62e39833bffa066a3c3ae8a52c4f951, chooses its reference,
GOOD angle and coefficient radii before the coupling. Its equations
(19)–(23) give the precise definitions

\[
 C_A=\max\{1,M_A^0/r_{\rm sub},3\rho_{\rm pre}/r_{\rm sub}\},
 \qquad
 0<\theta\le1,
 \qquad
 \delta_{\rm phys}=\frac{\theta}{C_A}\delta_{\rm pre}.
\]

Their remaining restrictions contain already fixed positive constants.
The later upper bound on the coupling does not redefine
\(\delta_{\rm phys}\).

I independently retrieved the stationary-mean source at the same
commit and checked blob a61cdece1bd80c217f6f532f1fdc7458f3509e22.
Its equations (1), (20), (21), and (23) state

\[
 \delta_*\le\frac{c}{13632\pi^2C_{\rm fin}},\qquad
 \|u_{*,j}\|_{\rm root}
       \le2B_C\mathcal M_F(\delta_*+12\rho_*).
\]

The source explicitly states uniformity in starting depth, compatible
volume and allowed holonomies, for its stated positive coupling interval.
I additionally retrieved the two referenced scalar inputs:

| Input at e381edb5441c9ff0dd4d900a9e31cf32453f075a | Verified Git blob |
|---|---|
| positive_reference_localization.md | b5c750da617affeabb176d4a4e73b39259453962 |
| all_depth_relative_centering.md | da2d98cb2e9dd074ebb4e0b5a6936fca75580022 |

They give \(c=(2/\pi)^{12}/722<1/722\) and
\(C_{\rm fin}\ge144\). Thus the original definitions imply
\(0<\delta_{\rm phys}\le\delta_{\rm pre}\le\delta_*<1\),
as used in the new exact field. No numerical value was substituted
for these inherited constants.

## 2. Complete matrix and gauge calculation

For the two noncommuting constant links in equation (5), I independently
multiplied their full SU(2) commutator. Its trace is

\[
 \left(1-\frac{\delta_{\rm phys}}4\right)^2
 +2\left(1-\frac{\delta_{\rm phys}}4\right)
                         \frac{\delta_{\rm phys}}4
 -\left(\frac{\delta_{\rm phys}}4\right)^2
 =1-\frac{\delta_{\rm phys}^2}{8}.
\]

The full matrix identity then gives

\[
 (\bar U_{12}-\mathbf1)^\dagger(\bar U_{12}-\mathbf1)
 =\frac{\delta_{\rm phys}^2}{4}\mathbf1,
 \qquad
 \|\bar U_{12}-\mathbf1\|_{\rm op}
 =\frac{\delta_{\rm phys}}2.
\]

The other five positive planes are identity. Among all 48 ordered
signed directions, exactly eight use that nontrivial plane and
forty are identity. A change of orientation or corner gives an
inverse or a conjugate, so the same chord result holds for every
occurrence. Periodic constant links give this background at every
compatible period; there is no boundary defect hidden at a seam.

A site gauge transformation conjugates each plaquette. Its operator
norm is unchanged. The conclusion therefore concerns the entire
gauge orbit, not an inconvenient choice of gauge representative.

## 3. Both radius bounds and all flat holonomies

In the original Pauli convention the exact real-link chord is

\[
 \left\|e^{iu_e^a\sigma^a/2}-\mathbf1\right\|_{
 \rm op}
 =2\left|\sin\frac{|u_e|}{4}\right|
 \le\frac{|u_e|}{2}
 \le\frac12\sum_{a=1}^3|u_e^a|
 \le\frac{3r}{2}.
\]

All four factors of an elementary plaquette are unitary. Exact
telescoping therefore yields the one-slot bound \(6r\).
Every flat reference has elementary plaquette equal to identity,
even when its winding holonomies are noncentral. Consequently the
displayed curved background cannot belong to any such chart if
\(r<\delta_{\rm phys}/12\). The proof never sets a flat toron's
winding loops to identity.

For two independent slots, the link chord is bounded by \(3r\),
and the complete plaquette chord by \(12r\). Hence the larger
two-slot union still misses the intrinsic background when
\(r<\delta_{\rm phys}/24\). This weaker threshold is the correct
one for that larger union.

I also checked the independent two-slot negative control. Choosing
all three coordinates in both slots, with oriented edge signs
aligned around the loop, gives the exact chord
\(2\sin(2\sqrt3r)\). On \(0<r\le1/16\), the alternating sine
inequality gives

\[
 \frac{2\sin(2\sqrt3r)}r
 \ge4\sqrt3(1-2r^2)>6,
 \qquad
 48(127/128)^2>36.
\]

Thus reusing the one-slot constant for both slots would be an
actual mathematical error. The new proof retains the required
second slot throughout.

## 4. Running sequence and stationary-domain scope

With the original moving radius and prescribed coupling,

\[
 r_cg_N^{3/4}
 =r_c\left(\frac{K_0}{\log N}\right)^{3/8},
\]

the two-slot exclusion is exactly

\[
 \log N>K_0
       \left(\frac{24r_c}{\delta_{\rm phys}}\right)^{8/3}.
\]

All quantities being raised to powers are positive, so the strict
inequality is preserved. The one-slot expression has 12 in place
of 24. The original coupling restrictions, the shared analytic
radius condition and, when required, the next-width restriction
\(\log(N/3)\ge16K_0\) remain imposed. They can hold simultaneously
at sufficiently large compatible periods because their thresholds
are fixed before the period is taken large.

The inherited implicit-function theorem centers its displacement
at the actual curved staircase. A displacement bound about that
staircase does not say that the staircase is flat. The new witness
therefore refutes a covering of the entire intrinsic background
domain by the shrinking flat-chart union. It does not determine
which backgrounds lie on an actual stationary-output graph.

I checked the cut-force identity and the conditional Gaussian
completion factor in equations (18)–(19). Full stationarity leaves
the negative derivative of the removed interaction after a cut.
If the cut Hessian is positive, the stated completion charge is
positive with coefficient \(1/(2g_{\max}^2)\). That quadratic
calculation neither guarantees an arbitrary-cut Hessian gap nor
replaces the nonlinear action and determinant factors.

## 5. Independent exact replay and acceptance

I executed from the repository root:

    python3 -I -B n1/research/stage41_domain_20261125/scalar/verify_intrinsic_flat_tube.py --check

The program exited zero and reproduced the deterministic certificate
byte for byte. It checked eight universal signed-link identities,
48 universal signed-plaquette identities, 169 independent full
complex-matrix products, 648 positive links, all 7,776 signed
plaquettes of the two complete period-three fields, 324 noncentral
flat winding loops, the full four-factor telescoping identity,
both slot constants, 24 radius inequalities, 24 running-sequence
inequalities and three stated negative controls.

The algebra samples do not numerically instantiate the inherited
intrinsic threshold. The arbitrary-period and arbitrary-gauge
claims follow from the written analytic argument, not finite
sampling. No physical gauge integral or source degree is removed.

**Accepted contribution:** an exact obstruction to that proposed
domain inclusion. **Remaining physical work:** control the full
generated scalar interaction on the intrinsic curved domain, or
prove a smaller domain together with the complete complementary
integral and all source, mass and cut-force bounds. Neither route
is completed by the counterexample. All milestone criteria and the
Wilson score 40 remain unchanged.

**Signed:** ChatGPT, GPT-6 Astra Pro, coordinating agent,
distinct mathematical reviewer under Li Botao.
