# Period-48 complete Ward conditioning

**Task:** Cliff40-14 / [Issue 148](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/148), Wilson–Majorana, frozen gate C16.  
**Human operator:** Li Botao. **Author:** ChatGPT, GPT-6 Astra Pro, terminal_normalization agent.  
**Input main:** aac65b7e7e20d09d761487254c62fb962c06301c.  
**Date:** 26 November 2026 UTC. **Scope:** this directory only.

The new calculation gives a period-48 reference for the original full Ward
mass condition with exact endpoint, denominator and derivative margins.
It also gives complete density/source error allowances and a quantitative
coupling-direction bound for the admitted mass branch. It records the failure
of direct use in the existing smaller mass chart.

## Exact result and limits

At \(N=48\), \(t=N/3=16\), throughout \(|m|\le1/2592\), the complete
reference expression has
\[
7506<D^*<8615,\qquad |H^*|<2047,\qquad
|\partial_mD^*|<62152,\qquad
237905<\partial_mH^*<548518,
\]
\[
H^*(-1/2592)<-90,\qquad H^*(0)>59,
\qquad
\partial_m\frac{H^*}{48D^*}>
\frac{829244893}{1781237400}>\frac9{20}.
\]
All six original scaled channels have modulus \(<203\); all six first
mass derivatives have modulus \(<2497\). Hence the reference has one
simple root in \((-1/2592,0)\), with no other root in the original cap.

| Result | Precise scope |
|---|---|
| Complete finite reference at 48 | All original clover planes, spin and colour contractions, spatial momenta, temporal images and harmonic terms. |
| Original interacting Wilson root | The new strict margins combine with PR81's separately reviewed, imported fixed-period \(C^1\) compact-measure limit. There is some \(g_{48}>0\); no numerical value or growing-period threshold is supplied. |
| Whole-source perturbation | Value errors at most \(1/20\) and complete mass-derivative errors at most \(1\) preserve a slope \(>2/5\). The proof gives explicit sufficient full density/source norms with \(g^2\) and finite-volume costs. |
| Coupling continuity | An explicit signed-measure bound on \(|\partial_\beta m_*|\), including every normalization, source and explicit \(\beta=4/g^2\) derivative, on compact admitted domains. |
| Period arithmetic | \(4\mid48\) and \(3\mid48\). Calendar size floors, patches and \(\mathrm{Fits}\) remain separate. |
| Common bare interval | The existing all-compact first ratio-three inverse bound 2592 and signed terminal normalization share \(|m|\le1/2592\). The full transformed operator and source contacts remain. |
| Existing smaller chart | \(|m_{*,0}|>59/548518>r_m/(2L)\) for its unchanged \(r_m=1/(2^{20}\pi^2)\), \(L\ge3\). This excludes direct insertion in that sufficient chart, not all possible charts. |

The physical root is one scalar renormalization condition. It does not control
the complete supersymmetry-breaking coefficient vector, establish the coupling
and wavefunction reset, admit an actual blocked history, or close C16.
There is no score, criterion, ownership, or assessment change.

## Files and reproduction

- [ward_period_conditioning.md](ward_period_conditioning.md): proof, full assumptions, all constants and source dictionary.
- [verify_ward_period.py](verify_ward_period.py): source-pinned interval replay and exact rational/symbolic interface checks.
- [ward_period_certificate.json](ward_period_certificate.json): every channel and derivative interval, exact dyadic endpoints, endpoint replays, counts, rational margins, provenance and scope.
- [verification.log](verification.log): actual author execution output and any clearly identified metadata-only proof-hash refresh.
- [source_registry.json](source_registry.json): fourteen immutable source pins, including frozen acceptance and the calendar definition.
- [CONTINUE.md](CONTINUE.md): exact remaining physical suppliers and handoff.
- [upstream/guo_n42_uniqueness/](upstream/guo_n42_uniqueness/): byte-identical PR164 derivative verifier and its PR163 value-program input.

From this directory:

    python -I -B verify_ward_period.py --check

To regenerate the executed certificate deliberately:

    python -I -B verify_ward_period.py --write

The author run uses Python 3.12.14, mpmath 1.3.0 and SymPy 1.14.0.
The interval precision is fixed at 32 decimal digits.
[requirements.txt](requirements.txt) pins the two Python packages.
Runtime provenance is reported but does not prevent replay on another
interpreter when all exact certificate results agree.

The verifier checks both vendored Git blob hashes and SHA-256 hashes.
The inherited derivative function receives \(N=48\); an inspected AST change
only appends its already-computed local diagnostic values to its return.
No arithmetic statement, summand, source term or derivative is changed.
The three endpoint evaluations call the unchanged value-only routine.

Executed finite checks include all \(2925\) spatial representatives with
multiplicities totaling \(48^3=110592\), all six channel intervals and their
first derivatives, exact zero-spatial values and derivatives, complete
normalization and coupling quotient algebra, and controls for omitted
source normalization, source-only contacts, the period-42 divisor mismatch,
the direct small-chart claim, and an incorrect Wilson-action normalization.
The last action control uses genuine compact centre-link backgrounds with
all six plaquettes equal to minus the identity.

The program does not perform a compact gauge integral, reconstruct the
analytic weak-coupling limit, evaluate an interacting RG history, or run Lean.
The separate internal AI review is supplied by the integrator; it is distinct
from this author calculation and is not human refereeing or formal verification.

## Attribution

The PR81 full compact \(C^1\) limit and sufficiently-large-period family,
Shaoyang Guo's PR163 complete value formula and N42 bracket, and PR164's
analytic derivatives and N42 uniqueness calculation are imported and credited.
PR163 records Guo's human operation with ChatGPT (Dot) research/review tracks;
PR164 records Li Botao with ChatGPT GPT-6 Astra Pro, ward_audit agent.
The existing complete source comparison, physical-transfer normalization,
bare fine gap, and PR157 whole-soul endpoint bound remain their authors'
results. The new content here is the period-48 enclosure and its explicit
root/source/coupling interfaces and sufficient-chart obstruction.
