# An explicit N=42 unique simple original Ward root

## Task, attribution, and exact scope

- Existing task: [Issue #104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104), Wilson–Majorana milestone B08; this is a bounded supplementary calculation, with the existing owner unchanged.
- Human operator: Li Botao. Calculation and proof preparation: ChatGPT GPT-6 Astra Pro, ward_audit agent. A distinct AI scope review is recorded separately before publication; none of this is human refereeing or formal verification.
- Repository input: main aac65b7e7e20d09d761487254c62fb962c06301c.
- Direct mathematical input: Shaoyang Guo's [PR #163, pinned at d27bb5bc2efd57a000b19f7e0f8d22d38497aa49](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d27bb5bc2efd57a000b19f7e0f8d22d38497aa49/n1/research/shaoyang-verified-evidence-20261126/B08). Its B08 files are unchanged from 262feedb2d12e8ae6676dddfa031e02259bdeffa.
- Analytic input: the original [PR81 proof, §1 and §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md), especially fixed-period uniform convergence with mass derivatives. Its compact-measure proof is imported at that stated scope, not inferred from a finite program.
- Output scope: this directory only. No scientific ledger, acceptance criterion, original physical source, action, owner, or score is changed.

Guo supplied the explicit full-probe leading bracket at \(N=42\). The new calculation supplies a strictly positive mass derivative on the entire original mass cap. Consequently the bracket has a **unique simple** root at this explicit period, and the inherited fixed-period \(C^1\) convergence transfers uniqueness and simplicity to every sufficiently small positive fixed bare coupling. No explicit coupling threshold, uniform period limit, critically tuned renormalization trajectory, or completion of B08 is established.

## Original fields and normalization retained

The regulator is the unfluxed \(42^4\) Wilson torus, with one adjoint Majorana field, periodic gauge links and spatial spin, and antiperiodic temporal spin. The separation is \(t=N/3=14\). The fields are exactly the full clover probe \(\chi=\gamma(F)\lambda\), the current \(S_0=\gamma(F)\gamma_0\lambda\), and the mixing field \(T_0=\gamma_iF_{0i}\lambda\) of PR81. All six oriented planes, every original color/spin contraction, and the two original scalar traces are retained. The centered time difference is evaluated from the separate \(t-1\) and \(t+1\) amplitudes.

Use Guo's scaled six channels \(c_i^*=N^4c_i/g^2\) and \((\tau_i^*,s_i^*)=N^5(\tau_i,s_i)/g^2\). Their fixed-period leading coefficients are understood in the following certificate. With the inherited definitions,

\[
D^*=c_1^*\tau_2^*-c_2^*\tau_1^*,\qquad
H^*=s_2^*\tau_1^*-s_1^*\tau_2^*,\qquad
\lim_{g\downarrow0}\mathfrak m(m,g)=\frac{H^*(m)}{42D^*(m)}.
\]

The zero-spatial clover term remains exactly the three electric entries \(-2/N\) and the three magnetic entries \(+1/N\); its fermionic factors retain both antiperiodic images. The other spatial momenta are summed with exact signed-permutation multiplicities totaling \(N^3\). The temporal sum is the exact pole sum with both images, not a truncated temporal integral. No source family, covariance, or harmonic mode is replaced.

## Certified first derivative on the full original cap

The complete interval is \(|m|\le1/2592\). Outward interval arithmetic, with every mass derivative evaluated analytically, gives the strict rational bounds

| Quantity | Certified bound on the entire cap |
|---|---:|
| \(D^*\) | \(7737<D^*<8615\) |
| \(H^*\) | \(|H^*|<1592\) |
| \(\partial_mD^*\) | \(|\partial_mD^*|<47809\) |
| \(\partial_mH^*\) | \(245908<\partial_mH^*<449166\) |
| Every one of the six scaled channels | absolute value \(<203\) |
| Every first mass derivative of those channels | absolute value \(<2098\) |

The inherited endpoint replay is executed again using the byte-identical original program:

\[
H^*(-1/2592)<-41,\qquad H^*(0)>91.
\]

In particular the leading numerator is strictly increasing throughout the entire cap, so there is exactly one leading root in \((-1/2592,0)\), and no second root elsewhere in the cap.

There is also a direct positive lower bound for the derivative of the **original Ward mass quotient**, not only for its numerator:

\[
\begin{aligned}
\partial_m\frac{H^*}{42D^*}
&=\frac{(\partial_mH^*)D^*-H^*(\partial_mD^*)}{42(D^*)^2}\\
&>\frac{245908\cdot7737-1592\cdot47809}{42\cdot8615^2}\\
&=\frac{1826478268}{3117165450}
=\frac{913239134}{1558582725}
>\frac12.
\end{aligned}
\]

The denominator floor and this inequality prove simplicity.

### How the first derivatives are enclosed

The independent verifier copies the exact value formula from the pinned program and adds its explicit product, quotient, square-root, and integer-power derivatives. It does not use finite differences.

For the fermion pole, retain PR81's \(b=1+m+w\), \(\omega_f\), and \(S^2\), where \(w\) is the sum of the three Wilson spatial defects and \(S^2\) is the sum of the three squared spatial sines. Then

\[
\begin{aligned}
\cosh\omega_f-1&=\frac{(m+w)^2+S^2}{2b},\\
\partial_m(\cosh\omega_f-1)
&=\frac{m+w}{b}-\frac{\cosh\omega_f-1}{b},\\
\partial_m\sinh\omega_f
&=\frac{\cosh\omega_f}{\sinh\omega_f}\,
  \partial_m(\cosh\omega_f-1),\\
\partial_me^{-\omega_f}
&=-e^{-2\omega_f}
  \bigl[\partial_m(\cosh\omega_f-1)+\partial_m\sinh\omega_f\bigr].
\end{aligned}
\]

The spatial zero momentum is handled by its exact powers of \(1+m\), separately from these nonzero-momentum pole formulas. The nonzero-momentum denominators stay strictly positive on the whole cap, as the verifier checks before square roots or division.

For the separated spin-scalar coefficient \(a=(b^2-1-S^2)/(4b^2\sinh\omega_f)\) already used in the original local-plaquette proof,

\[
\partial_ma
=\frac1{2b\sinh\omega_f}
-a\left(\frac2b+\frac{\partial_m\sinh\omega_f}{\sinh\omega_f}\right).
\]

Every integer image power is differentiated exactly. SymPy checks the displayed differentiation identities before the interval replay. Mass-independent clover Gram entries and exact spin traces remain the inherited ones. Sine and cosine bounds use the same rational Machin enclosure and Taylor remainders as Guo's program. The computation therefore encloses the full finite derivative, including all spatial modes, images, and centered time differences.

## Transfer to positive bare coupling

At fixed \(N=42\), PR81 §1 supplies uniform convergence on this compact mass interval for the six scaled channels and their first mass derivatives as \(g\downarrow0\). The oriented compact vacuum normalization is nonzero for sufficiently small positive \(g\), as in that same source proof.

The strict denominator floor persists by uniform convergence. The two strict endpoint signs persist by convergence at those two points. The quotient and its first derivative then converge uniformly, because division is performed only after retaining a common strictly positive denominator lower bound. Choose the positive coupling interval small enough that the quotient derivative differs from its leading value by less than \(1/4\). On this interval the exact original Ward mass has mass derivative greater than \(1/4\) throughout the cap, and has opposite endpoint signs.

The intermediate value theorem gives a root in \((-1/2592,0)\); the derivative bound gives uniqueness on the whole cap and simplicity. For each \(g>0\), the finite compact integrals are real analytic in \((m,g)\): the original Grassmann integrals are finite Pfaffian minors, and the compact gauge integral permits differentiation on a neighborhood of any positive \(g\). The implicit function theorem gives local real-analytic root branches; uniqueness makes them agree on overlaps. Hence the root is real analytic throughout some interval \(0<g<g_{42}\), where \(g_{42}>0\) is supplied qualitatively by the imported convergence theorem.

**No analytic extension to \(g=0\) is asserted. No explicit lower bound for \(g_{42}\), and no bound uniform as the period grows, follows from this packet.**

### An explicit conditional \(C^1\) error budget

This is a sufficient intake condition for a future physical finite-coupling calculation, not a verified error estimate for that measure.

Suppose the exact six finite-coupling scaled channels differ from their leading values by at most \(1/20\), and their mass derivatives differ by at most \(1\), uniformly on the full cap. From the already certified leading caps, either determinant has value error at most

\[
4\cdot203\cdot\frac1{20}+2\left(\frac1{20}\right)^2
=\frac{8121}{200}.
\]

Each derivative of a two-term determinant has error at most

\[
4\cdot203\cdot1+
4\cdot2098\cdot\frac1{20}+
4\cdot\frac1{20}\cdot1
=\frac{6159}{5}.
\]

Therefore the exact finite-coupling expressions satisfy

\[
\begin{aligned}
D^*&>\frac{1539279}{200}>0,\\
H^*(-1/2592)&<-\frac{79}{200}<0,\\
H^*(0)&>\frac{10079}{200}>0,\\
\partial_mH^*&>\frac{1223381}{5}>0.
\end{aligned}
\]

These inequalities already imply a unique simple numerator zero and a nonzero original Ward denominator. The error assumptions must refer to the original signed normalized source contractions, including the physical vacuum denominator. Guo's exact division budget \((v+203u)/(1-u)\le1/20\) with \(u\le1/8122\), \(v\le1/40\) supplies a sufficient value-level normalization condition; a corresponding physical derivative bound remains an additional requirement.

## Reproduce and inspect the evidence

Run from this directory:

    python -I -B verify_n42_uniqueness.py

Dependencies are pinned in requirements.txt. The checked source is vendored only to make the replay self-contained:

- Original path: n1/research/shaoyang-verified-evidence-20261126/B08/ward_finite_tree_interval.py.
- Original Git blob: 9c7962c316e36d885f130d6bd80a36193ad1cb82.
- Exact size: 6763 bytes.
- SHA-256: 2db5d2914dcf66a6be847b347bba0c76a53e8574011753a272a500797817095a.

The verifier rejects a source hash mismatch. verification.log is the actual local run, not a fabricated expected-output file. The source proof supplies the analytic compact-integral transfer; the program certifies only the displayed finite leading coefficients, their exact first mass derivatives, and the rational error-budget arithmetic.

## Remaining construction estimate

The next B08 obligation is unchanged: obtain the physical repeated-renormalization trajectory with the original transported sources and signed normalizer, while proving that every output lies in the required next-step locality/source domain. An explicit-period original Ward root at arbitrarily small fixed bare coupling does not supply that trajectory or a bound along the prescribed running coupling. The official construction score receives no new point from this supplementary result.
