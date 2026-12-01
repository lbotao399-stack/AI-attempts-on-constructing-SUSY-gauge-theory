# Supersymmetry estimates for the complete physical blocking step

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Authors: ChatGPT, GPT-6 Astra Pro, root, `determinant_curvature`,
`physical_mass`, and `task_map_audit` agents.

Task [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
Cliff40-15, under [the twenty-task map](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/134).
Route: Wilson gauge action and one adjoint Wilson Majorana field.
Input main: `aac65b7e7e20d09d761487254c62fb962c06301c`.
Branch: `work/149-supersymmetry-closure`, targeting `main`.

**Result:** supersymmetry gives a full-multiplet cancellation with an
explicit cutoff gain, an exact relation between physical coupling
response and the original supercurrent contacts, and a nonexpanding
transport of the complete symmetry-breaking insertion. The comparison
with the prescribed coarse transformation has an explicit fermion
derivative price. These are bounded contributions to unchanged C15;
the full interacting closure theorem remains open.

## 1. Pair the complete multiplet before taking absolute values

The [paired determinant proof](paired_determinant/paired_wilson_heat.md)
keeps all four vector positions, the complete complex ghost pair,
four Majorana spin positions, all three colors, and every momentum.
This is the flat Feynman-gauge quadratic comparison; it does not add
ghost variables to the original compact physical integral.
The common orbital heat coefficient cancels exactly:

\[
\frac12\,4-1-\frac14\,4=0.
\]

In the proof's inherited notation, \(\widehat k_\mu=2\sin(k_\mu/2)\),
\(W(k)=\widehat k^2/2\), and
\(F(k)=\sum_\mu\sin^2 k_\mu+W(k)^2\). The complete flat Wilson
remainder satisfies the all-momentum bound

\[
0\le F(k)-\widehat k^2
=2\sum_{\mu<\nu}(1-\cos k_\mu)(1-\cos k_\nu)
\le\frac3{16}(\widehat k^2)^2.
\]

For physical spacing \(a>0\) and physical heat time \(t>0\), the
complete infinite-volume paired density consequently obeys

\[
0\le 3a^{-4}\int_{[-\pi,\pi]^4}\frac{d^4k}{(2\pi)^4}
 \left[e^{-t\widehat k^2/a^2}-e^{-tF(k)/a^2}\right]
\le\frac{9\pi^2a^2}{64e^2t^3}.
\]

The proof also gives the finite-torus bound uniform in all flat
holonomies and an explicit periodic-versus-antiperiodic remainder,
including its temporal-holonomy Hessian. The thermal remainder is a
physical finite-period effect; it is not declared zero at fixed volume.
The complete compact normal square retains both curvature and Wilson
commutators. Their linear spin traces vanish, but products survive.

Integrating this flat estimate over auxiliary proper-time shells with
length ratio three gives the complete per-cell sum
\(91\pi^2/(1728e^2)\). That partition has not been identified with the
actual October block or its Jacobian. Its first shell has no small
cutoff ratio. The interacting local heat or resolvent estimate is
still missing.

The continuum curvature comparison also keeps the surviving logarithm:
the complete coefficient is \(-3/4\), versus \(-11/12\) for pure
Yang--Mills. In the inherited \(\beta=4/g^2\) convention, the corresponding
one-loop normalization is \(\Delta\beta=-3\log L/\pi^2\).
This known coefficient is checked for conventions; it is not a new
nonperturbative running trajectory.

## 2. Use the Ward identity to control the physical coupling response

The [coupling-response proof](ward_response/supersymmetric_coupling_response.md)
uses the original odd transformation \(Q_\xi\), original clover--gluino
source \(\chi_x\), and all \(12V\) Majorana generators, where \(V=N^4\)
is the number of sites. Exact Berezin integration gives, for every
ordered original source polynomial \(O\),

\[
\left\langle\frac12\lambda^TCD_W\lambda\,O\right\rangle
=-6V\langle O\rangle
 +\frac12\left\langle\lambda^T\partial_\lambda O\right\rangle.
\]

The complete supersymmetry variation of \(\chi\) supplies the clover
gauge energy and \(3/4\) of the fermion action, plus the explicitly
computed finite-lattice kinetic mismatch. Combining these identities
centers the gauge vacuum response at exactly \((3/4)6V=9V/2\).
Equations (11), (12), and (17) of that proof give the full observable,
vacuum, and mixed coupling--mass responses. Equation (19) prices the
observable response by the computed action mismatch, the complete
current, and the original breaking insertion. Every gauge-dependent
source row is varied.

The original hopping-field normalizer retains its factor
\((2\kappa)^{6V}\), where \(\kappa=1/[2(m+4)]\). Its logarithmic
mass derivative contributes exactly \(-6V/(m+4)\), and each hopping
source row retains \((2\kappa)^{-1/2}\) and its mass derivative.
This mass-only factor does not change the fixed-mass coupling response
or its mixed coupling--mass derivative.

The legitimate thermal test is \(f(x)=e^{i\pi x_0/N}\); its exact
derivative has magnitude \(\sin(\pi/N)\), including the seam. The
all-momentum kinetic comparison retains the Wilson term, mass, all
four clover leaves, and both endpoint phases. The resulting physical
kinetic bound contains a Wilson contribution linear in \(a\). Thus
the paired Gaussian \(a^2\) gain does not imply that every source
defect has that gain.

The positive Wilson-minus-clover completion is inherited from main.
The new calculation uses it inside the full supersymmetry/Euler
response. The Euler identity is applied to the original quadratic
Majorana action; generated coarse interactions are retained and are
not assumed to have the original quadratic form.

## 3. Transport the full breaking insertion through the actual block

The [transport proof](block_transport/ward_transport.md) uses the
existing C10 exterior decomposition norm at Majorana radius two,
with every original source radius retained. The physical ratio-three
Gaussian has mean \(Q\lambda/\sqrt3\), covariance \(C^{-1}/3\), and
normalization \(3^{-6V_c}\). Only \(\|Q\|\le1\) is needed; the
centered raw average need not be a coisometry.

The complete observable pullback, denoted \(\operatorname{Block}_j\)
in that proof, obeys

\[
\|\operatorname{Block}_jO\|_{2,\rho}\le\|O\|_{2,\rho},
\qquad
\|\operatorname{Ward}^{\rm transported}_{j+1}\|_*
 \le\|\operatorname{Ward}_j\|_*.
\]

Here \(\operatorname{Ward}_j\) is the nonzero physical breaking
functional, defined on the full source algebra in equation (4) of the
transport proof; the star denotes the dual of that full norm. The
effective radius is \(\sqrt3\). Its remaining radius gives the
explicit full fermion-derivative cost

\[
\frac1{2-\sqrt3}=2+\sqrt3.
\]

The normalized gauge kernel is positive in this kinematical estimate.
The physical Berezin/Haar functional may be signed. No additional
conditional physical inverse is introduced by the global transport.
The unit is retained, so this is nonexpansion, not strict contraction
or a supersymmetry restoration rate.

Equations (9)--(15) retain the complete mismatch with a prescribed
coarse transformation: all gauge tangents, the varied fermion average,
and the derivative of October's field-dependent tag likelihood and
noise representation. Normalization makes the law derivative vanish
on the unit only. Equation (6a) also transports every original
source-row contact explicitly; a fine current is not silently replaced
by the bare current at coarse links.

The induced-current identity is polynomial before division by a coarse
density. Its action form requires a nonzero body. The bare first-step
existence bound in (17a) is extensive and does not prove a uniform
inverse at later interacting steps. No four-supercharge algebra follows
from this single transported Ward identity.

## 4. Exactly what is new

| Input already present | Addition in this packet |
|---|---|
| Original Wilson symbol and full Ward variation | Sharp Wilson-symbol remainder, explicit paired heat constants, physical cutoff gain, thermal winding and full holonomy Hessian bounds |
| Positive Wilson-minus-clover identity | Its use in the complete coupling, vacuum, and mixed mass response, with the exact \(9V/2\) constant |
| Finite-cutoff Ward identity and coefficientwise Fubini transport | Nonexpansion in the actual C10 norm; full fermion derivative price \(2+\sqrt3\); explicit October law commutator |
| Known continuum one-loop coefficient | A complete spin/color normalization check, not additional trajectory credit |

The [source audit](block_transport/source_audit.md) and
[source registry](block_transport/source_registry.json) distinguish
native arguments, the deterministic stage30 map, the October stochastic
kernel, and separate open pull requests. No regulator transfer is implied.

## 5. The next analytic estimate

The new response identity makes a specific supersymmetry route available:
bound its original connected current and breaking insertions, then
transport those complete insertions with their source contacts. The
same step must also control the curved paired determinant and the
comparison with the physical coarse transformation.

All of these bounds must use one actual interacting Wilson law, one
admitted field domain, one source normalization, and the actual scale
calendar. The original small-field component, complement, critical
physical-source estimates, complete induced interactions, and every
output-to-next-input constant still have to be joined. Fixed-background
heat bounds and global nonexpansion cannot replace those obligations.

The unchanged C15 criterion and counterexample tests are recorded in
[work_packet.md](work_packet.md). C15, C16, and Wilson E07 remain open;
the official route totals remain **25 / 26 / 40**.

## 6. Verification and review

From the repository root, run:

```sh
python3 -I -B n1/research/cliff40_20261126/15/supersymmetry/reproduce.py --check
```

The scripts use Python and SymPy; the transport verifier uses only the
standard library. Exact finite certificates and a second thermal-symbol
calculation accompany the written analytic proofs. The manifest pins
every science and review file by SHA-256. The finite controls do not
certify the analytic uniformity statements or full closure.

Separate internal same-family AI review is recorded in
[paired heat review](paired_determinant/independent_review.md),
[coupling response review](ward_response/independent_review.md), and
[transport review](block_transport/independent_review.md).
The root integration is separately checked in
[integration_review.md](integration_review.md). None is external human
refereeing or a Lean proof.
