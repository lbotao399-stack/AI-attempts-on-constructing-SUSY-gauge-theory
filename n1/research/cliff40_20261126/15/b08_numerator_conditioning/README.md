# Original Ward numerator, constructive conditioning and complete negative-mass sources

Human operator: Li Botao. AI contributors: ChatGPT, GPT-6 Astra Pro,
`/root`, `/root/mass_domain_research`, `/root/conditioning_research`, and
`/root/source_norm_research`. Task: Issue 149, `cliff40-15`, under original
B08 / Issue 15. Input: `30810e06fc34b9fec1fdde22d1fe6f96723cf292`, PR 166.

The requested target is 40.35. This packet supplies new bounded results;
the actual tuning-domain estimate is still missing. The accepted original
theta-zero Wilson score remains **1008/25 = 40.32 under map 1.3.0**.
Original B08 remains open. The native scores remain 25 and 26, and the
general-theta construction is unassessed. No weight or acceptance is changed.

## 1. Complete original numerator and mass response

Use the original amplitudes, with hats denoting unnormalized integrals,

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1
=Z_N^2\delta,
\qquad \mathfrak m=P/\widehat\delta.
\]

For \(3\mid N\), \(N\ge36\), \(t=N/3\), and \(\beta\ge4\), the
[complete numerator calculation](mass/full_ward_numerator_calibration.md)
gives

\[
\boxed{\begin{aligned}
\deg_mP&=12N^4-2N/3,\\
[m^{12N^4-2N/3}]P
&\ge\frac{288e^{-48\beta N^4}}{(10816\beta^2)^{2N/3}}>0,\\
\deg_m\big((\partial_mP)\widehat\delta-P\partial_m\widehat\delta\big)
&=24N^4-4N/3-2,\\
[m^{24N^4-4N/3-2}]
\big((\partial_mP)\widehat\delta-P\partial_m\widehat\delta\big)
&\ge\frac{884736e^{-96\beta N^4}}{(10816\beta^2)^{4N/3}}>0.
\end{aligned}}
\]

Here square brackets extract the displayed mass coefficient. The proof
calculates the complete supercurrent traces and uses the accepted complete
transfer bounds for the original electric and magnetic clovers. Both
independent gauge integrations remain in every product. The full defect,
including its cubic term, is retained through the exact original Ward identity.

These are signs of highest coefficients, not finite-mass endpoint signs or
positive-slope estimates. The proof also gives an exact algebraic example
showing why these coefficient data and the original Ward algebra do not
exclude a common zero of numerator and determinant. The example is explicitly
not a Wilson measure. No physical tuning root is inferred from it.

## 2. Constructive calibration with an improved absolute margin

For every \([m_-,m_+]\subset[-1/2592,1/2592]\) of positive width, the
[constructive determinant proof](conditioning/constructive_original_mass_calibration.md)
gives a fixed grid with exactly \(12N^4-2N/3\) nodes, a prescribed bound
on the excluded mass measure, and a closed interval of width at least

\[
\frac{m_+-m_-}{2(12N^4-2N/3)}
\]

on which

\[
\boxed{\begin{aligned}
|\delta(m,\beta)|\ge{}&
\frac{3072e^{-48\beta N^4}(12N^4-2N/3-1)!}
{(10816\beta^2)^{2N/3}(8+1/2592)^{12N^4}}\\
&\times
\left(\frac{m_+-m_-}{4(12N^4-2N/3-1)}\right)^{12N^4-2N/3-1}.
\end{aligned}}
\]

At this same guaranteed width, the improvement over the accepted bound is
the exact factor

\[
(12N^4-2N/3-1)!
\left(\frac{12N^4-2N/3}{12N^4-2N/3-1}\right)^{12N^4-2N/3-1}.
\]

The proof also supplies a common absolute and logarithmic-response bound
on at least one quarter of every interval, and an explicit positive-width
component of that set. The fixed grid eliminates unknown root locations
from its certificate; evaluating its full interacting amplitudes remains a
separate calculation. At \(N=36\) it already has 20,155,368 nodes.

The earlier calibration leaf B08.2.2.1 was complete at the input. This
stronger calibration neither places a tuned mass in the selected set nor
establishes adequate critical-domain conditioning.

## 3. The complete source polynomial at negative mass

The [reflected-mass comparison](sources/reflected_mass_full_sources.md)
bounds the full exterior norm of the original source polynomial at real
mass \(m\) by the positive real source probe at \(|m|\). Its proof uses
the exact imaginary chirality probe from the full-source identity, keeps both
complete chirality blocks and the kinetic coupling between them, and extends
through every kernel by complementary Pfaffian minors. It retains the actual
hierarchical source rows, every ordered source coefficient, and saturation.

After integration, the original signed partition remains the normalizer.
The exact comparison price is

\[
\frac{Z_N(|m|,\beta,0)}{Z_N(m,\beta,0)}
\le\left(\frac{1+|m|}{1+m}\right)^{6N^4},\qquad m>-1.
\]

The theorem combines this price with the previously proved local inverse
moments to give a complete finite source sum at fixed external radii.
It also allows arbitrary bounded joint gauge spectators in the stated
integrated norm. The bound is uniform on

\[
-\frac1{12N^4}\le m\le\frac1{2592},
\]

with the stated fixed-source, physical-resolution and auxiliary-cube
hypotheses. It does not supply a uniform conditional background norm.

The [summed theta-interface calculation](sources/summed_theta_interface_sources.md)
places each differentiated link on an auxiliary cube boundary. The inverse-gap
majorant is then constant on that link orbit, while every actual physical
source row and its budget remain. Its exact normalized one-link factor is
\(2419200\beta/427\), followed by the displayed angle, mass and complete
moment factors. The full Ward sum retains both endpoints, all directions,
colors and spinors.

For lattice spacing \(a\) and an ordered source subset \(I\), whose cardinality
\(|I|\) is its source degree, the original supersymmetry-parameter conversion
gives

\[
\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys},
\qquad
a^{|I|/2}\|\xi_{\rm cell}\|_2
=a^{(|I|-1)/2}\|\xi_{\rm phys}\|_2.
\]

Consequently the linear source coefficient has no positive power of \(a\)
in this bound. The complete Ward norm at a bounded physical supersymmetry
parameter is not proved to vanish. The fine physical clover costs and the
shrinking angle domain also remain explicit.

The negative tube is too narrow for a visible interacting trajectory on
the prescribed \(g_N^2=K_0/\log N\) family with fixed \(K_0>0\).
For an odd thermal weight bounded below by a fixed positive multiple of
\(N^{-p}\), where \(p\ge0\), the accepted theorem requires

\[
\limsup_{N\to\infty}
\frac{N[m_N+g_N^2/146279772979200]_+}{\log N}
\le16(4+p).
\]

For a sequence inside the displayed tube, the expression is instead bounded
below eventually by

\[
\frac{K_0N}{146279772979200(\log N)^2}
-\frac1{12N^3\log N}\longrightarrow+\infty.
\]

The notation and visibility hypothesis are those of the pinned compact
Ward-root theorem, reproduced in the source proof. Thus this extension
cannot be counted as the missing visible critical-domain inclusion.

## 4. What still separates the proof from the requested target

On the same physical coupling data, the original condition still requires
admissible masses with

\[
\widehat\delta_N(m_N,4\log N/K_0)\ne0,
\qquad
N\frac{P_N(m_N,4\log N/K_0)}
{\widehat\delta_N(m_N,4\log N/K_0)}\longrightarrow0.
\]

The determinant and full response losses must be sufficient on the actual
domains used by that argument. The same family must remain in its required
locality and complete source domain. The new highest coefficients, grid and
source comparison do not establish these conclusions. There is no new
completed atomic gate, so a change from 40.32 to 40.35 is not justified.

The source files retain their immutable provenance and original authorship.
Separate internal AI analytic reviews, finite replays and the scope decision
are recorded in `reviews/`. Finite checks certify the exact examples and
identities they execute; they do not certify the arbitrary-volume analysis
or an interacting continuum construction.

## 5. Verification and distinct internal reviews

The three read-only programs passed **113 declared exact finite checks**:
36 complete numerator/spinor/response checks, 20 constructive-calibration
checks, and 57 source/minor/interface checks. The coordinating replay left
all 37 author files byte-identical. The general analytic claims have their
separate proofs and internal reviews; no finite replay evaluates the complete
interacting gauge integral or supplies its missing critical trajectory.

| Calculation | Exact finite program | Distinct internal AI analytic review |
|---|---|---|
| Complete original numerator | [Verifier](mass/verify_full_ward_numerator_calibration.py) | [Mass review](reviews/mass_analytic_review.md), by `/root/conditioning_research` |
| Constructive determinant calibration | [Verifier](conditioning/verify_constructive_original_mass_calibration.py) | [Conditioning review](reviews/conditioning_analytic_review.md), by `/root/mass_domain_research` |
| Reflected mass and summed theta interfaces | [Verifier](sources/verify_reflected_mass_full_sources.py) | [Source review](reviews/sources_analytic_review.md), by `/root/mass_domain_research` |

[Gate-by-gate scope decision](reviews/continuation_scope_review.md) ·
[Verification manifest](verification_manifest.json) ·
[Evidence manifest](evidence_manifest.json).

From the repository root, the executed commands are:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/verify_full_ward_numerator_calibration.py
python3 -I -B n1/research/cliff40_20261126/15/b08_numerator_conditioning/conditioning/verify_constructive_original_mass_calibration.py
python3 -I -B n1/research/cliff40_20261126/15/b08_numerator_conditioning/sources/verify_reflected_mass_full_sources.py
```

The local replays used Python 3.12.14 and SymPy 1.14.0. The conditioning
checker uses only Python's standard library and exact rational arithmetic.
