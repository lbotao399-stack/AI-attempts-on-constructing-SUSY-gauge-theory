# Remaining B08 scope and the next physical response supplier

Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_transport_closure`.  
Input: PR 166 at `1dec137e4844d857daa04947614ccaa66dc733da`.  
Machine receipt date: 27 November 2026 UTC.

**Decision.** The accepted score remains \(403/10=40.3\). A quantitative
complex-coupling neighborhood of the complete physical partition on the
entire signed mass cap would be useful new analysis. It would not by itself
complete any remaining B08 part. The original determinant margin on the
actual tuning domain, the physical mass residual, and the compatible
trajectory remain the relevant missing suppliers.

All cited source copies have immutable commits and Git blobs in
[`source_registry.json`](source_registry.json). The current input, including
the acceptance text below, is pinned independently of later research edits.

## 1. What is still required

The [original PR75 prescription](sources/original_condition.md), authored by
Claude Code, Anthropic `claude-fable-5-2`, under Li Botao, is

\[
\begin{aligned}
\delta&=c_1\tau_2-c_2\tau_1,\\
\mathfrak m&=\frac{s_2\tau_1-s_1\tau_2}{\delta},\\
\widehat\delta&=Z_N^2\delta,\\
P&=\widehat s_2\widehat\tau_1-
   \widehat s_1\widehat\tau_2.
\end{aligned}
\]

The hats retain the original unnormalized physical amplitudes. The probe,
all six contractions, their spinor positions, and the common original
normalization are unchanged. The prescribed Wilson limit has

\[
3\mid N,\qquad t=N/3,\qquad
g_N^2=K_0/\log N,\qquad \beta_N=4\log N/K_0,
\qquad |m_N|\le1/2592,
\qquad N\mathfrak m_N(m_N)\longrightarrow0.
\]

The [updated PR75 scope](sources/condition_updated.md) explicitly separates
this original condition from the replacement called RC-prime. No such
replacement is made here.

The [current ledger](sources/current_ledger.json) retains the full original
B08 acceptance. Its Wilson parts are:

| Part | Exact weight | Current status | Remaining scientific content |
|---|---:|---|---|
| B08.1 | \(1/5\) | Complete | Existing finite physical prescription and complete response identities. |
| B08.2.1 | \(1/10\) | Complete | Existing simultaneous finite regular domains and their stated relative control. |
| B08.2.2 | \(1/10\) | Partial | Original physical determinant conditioning on the actual domains used for tuning, including the required absolute scale and full same-law source comparison. |
| B08.3 | \(1/5\) | Partial | Actual mass choices at the prescribed couplings, with exact roots or a controlled residual sufficient for \(N\mathfrak m_N\to0\). |
| B08.4 | \(1/5\) | Open | One compatible interacting bare trajectory with additive tuning control. |
| B08.5 | \(1/5\) | Partial | The actual critical locality/source domain and identification of the full renormalized soft-mass coefficient, including induced higher-fermion terms. |

The six weights sum exactly to one. Original Wilson B08 remains open.
The native assessments are separate and receive no Wilson inference.

B08.2.2 does not require an arbitrarily larger global strip or a physical
gap. It does require the domains actually used by the argument. A finite
interval chosen away from determinant zeros is not automatically a tuning
domain. B08.3 permits a sufficiently controlled residual; exact finite-cutoff
roots and a specific endpoint bracket are sufficient methods, not additional
universal requirements. B08.4 and B08.5 do not add all of C14 or C15 as hidden
prerequisites. These qualifications preserve the existing acceptance.

Products of integrated physical amplitudes continue to use two independent
physical integrations. A bound for one auxiliary normalized kernel, or a
replacement by a common integration variable, does not estimate the original
determinant.

## 2. Fixed-period weak coupling does not select the running family

The [compact Ward-root theorem](sources/compact_ward_root.md), at immutable
commit `43e9be571916c970549ea327bff3f362dd98b2b1`, proves for the complete
physical probe the ordered limit

\[
\lim_{N\to\infty}\lim_{g\downarrow0}
N\mathfrak m(z/N,g)=z
\]

with its stated \(C^1\) control. At each sufficiently large fixed period,
the theorem supplies a simple root for sufficiently small positive coupling,
with a threshold allowed to depend on that period. Its refined root satisfies

\[
\lim_{N\to\infty}N^4\lim_{g\downarrow0}m_{*,N}(g)
=-\beta_\chi,
\qquad \beta_\chi>0,
\]

where \(\beta_\chi\) is the explicit full-probe coefficient defined in that
source. Neither conclusion places \(g_N^2=K_0/\log N\) below the allowed
fixed-period threshold.

The already published
[ordered-limit separation](sources/ordered_limit_separation.md) proves an
actual physical upper bound on the original determinant near masses of size
\(N^{-4}\) along the simultaneous coupling family. Under its explicit
finite hypotheses,

\[
\left|\frac{N^9\delta}{g^4}\right|
\le
\frac{2N^{-3/2}}
     {15910068081600^2(\log N)^4}
\longrightarrow0,
\]

whereas the corresponding ordered weak-coupling limit is positive. This
does not disprove a correctly additively shifted interacting critical mass.
It prevents direct transfer of that particular ordered determinant margin
to the running family near zero mass.

The existing
[terminal Ward-root stability theorem](sources/terminal_ward_root_stability.md)
already gives the exact finite comparison interface: complete amplitudes
and their mass derivatives must be compared to an actual reference, with
the stated denominator, endpoint and slope margins. Writing that interface
again would supply neither the physical comparison nor new credit.

### A bounded analytic counterexample to the continuation shortcut

The following family is an **auxiliary scalar analytic family**, not the
Wilson integral. Its sole purpose is to test a proposed logical inference.
Use the existing cap \(\varepsilon=1/2592\) and the positive coefficient
\(\beta_\chi\) just described. For sufficiently large \(N\), so that
\(\beta_\chi/N^4\le\varepsilon\), set

\[
\widehat\delta_N(m,\beta)=1,\qquad
P_N(m,\beta)=m+\frac{\beta_\chi}{N^4}
                  +2\varepsilon e^{-\beta/N}.
\tag{1}
\]

This is entire in \(\beta\) and polynomial of degree one in \(m\). On
\(\beta\ge4\), \(|m|\le\varepsilon\), it obeys

\[
\begin{aligned}
|P_N|&\le4\varepsilon,&
\partial_mP_N&=1,\\
|\partial_\beta^qP_N|&\le2\varepsilon N^{-q}
&& (q\ge1),\\
\partial_m^a\partial_\beta^qP_N&=0
&& (a\ge1,\ q\ge1),\\
\partial_m^aP_N&=0 && (a\ge2).
\end{aligned}
\tag{2}
\]

Its unique simple root is

\[
m_{*,N}(\beta)=-\frac{\beta_\chi}{N^4}
                       -2\varepsilon e^{-\beta/N}.
\tag{3}
\]

For each fixed \(N\) and each \(M>\beta_\chi\), the inequality

\[
\beta\ge N\log\frac{2\varepsilon N^4}{M-\beta_\chi}
\]

places the root in \([-M/N^4,0]\), once this interval lies in the cap.
The ordered limits are exactly

\[
\begin{aligned}
\lim_{N\to\infty}\lim_{\beta\to\infty}
NP_N(z/N,\beta)&=z,\\
\lim_{N\to\infty}\lim_{\beta\to\infty}
N^4P_N(\zeta/N^4,\beta)&=\zeta+\beta_\chi.
\end{aligned}
\tag{4}
\]

Their displayed mass-coordinate derivatives are exactly one. Thus they
also hold in \(C^1\) on every compact interval in the displayed coordinate.

For every fixed \(K_0>0\), choose \(N\) divisible by three and large enough
that

\[
N\ge e^{K_0},\qquad
N\ge\left(\frac8{K_0\log2}\right)^2.
\]

Since \(\log N\le\sqrt N\) for \(N\ge1\),

\[
\frac{\beta_N}{N}
=\frac{4\log N}{K_0N}\le\frac{\log2}{2},
\qquad
2\varepsilon e^{-\beta_N/N}\ge\sqrt2\,\varepsilon
>\varepsilon.
\tag{5}
\]

The root (3) is therefore outside the signed cap at the prescribed running
coupling. The determinant is identically one and the mass derivative is
identically one: no denominator zero or vanishing slope is involved. Root
exit alone defeats the inference. Exact all-order upper response bounds,
entire coupling dependence, and deletion of countably many coupling
parameters do not repair it.

A known simple root also does not imply that a full numerator discriminant
is nonzero as a function of coupling: an unrelated factor may be repeated
identically. A full numerator–denominator resultant can likewise vanish
identically because of an unrelated shared factor. Any continuation argument
would need a justified local factor or branch analysis, together with the
actual no-exit and denominator control required on that branch.

## 3. What the existing response and analyticity results already give

| Exact input | Already proved | What is not supplied by that input |
|---|---|---|
| [PR158 complete physical response](sources/coupled_physical_response.md), Sections 2–3 | All mixed finite mass/coupling marks, explicit current derivatives, all contacts and normalized chain rules. | A uniform polynomial physical complex-coupling neighborhood on the full signed cap. Its displayed source budget retains an exponential volume factor. |
| [Local physical mass sources](sources/local_mass_sources.md), Sections 3–5 | Every mass-source coefficient, the original physical normalization, and nonempty complex mass neighborhoods. | A coupling deformation estimate for the complete physical normalization. |
| [Complete canonical curvature bound](sources/complete_canonical_curvature_bound.md), Section 5 | The inherited full physical complex mass radius and source norm. | The proposed signed-cap complex-coupling improvement. |
| [Canonical kernel transport](sources/canonical_kernel_transport.md), Section 3 | Complex coupling control of the stated normalized auxiliary kernel law. | Control of the signed physical vacuum normalization. |
| [Full coarse transport](sources/full_coarse_transport.md), Section 3 | Complete auxiliary noise integration and its normalized coupling derivatives. | An absolute physical determinant anchor or transfer to an unproved physical density comparison. |
| [Prior physical current response](sources/polynomial_full_current_response.md), Sections 1–6 | Complete positive electric moments and polynomial zeroth and first current response bounds on the original physical trace. | All-order mixed polynomial current bounds or the proposed joint physical zero-free disk. |
| [Original running domains](sources/original_ward_running_domains.md) | A common allowed running family outside a countable exceptional set, positive-width regular mass intervals, relative mass conditioning, and finite full-source disks. | Their location in an actual critical domain, an absolute determinant anchor, or a tuned physical residual. |

In particular, PR158 already proves, for a complete original source
\(\mathcal O\),

\[
\partial_\beta^p\partial_m^q\widehat{\mathcal O}
=\sum_{r=0}^p\sum_{s=0}^q
{p\choose r}{q\choose s}
\widehat{
(-S_W/4)^{p-r}(-\Sigma)^{q-s}
\partial_\beta^r\partial_m^s\mathcal O}.
\tag{6}
\]

Here \(\Sigma\) is exactly the full mass insertion of that source. The
explicit coupling-dependent cubic defect retains its derivatives
\((-1)^pp!\beta^{-p-1}\). The old complete coefficient bound includes

\[
\frac{(m+8)^{6N^4-k}}{(1+m)^{6N^4}},
\]

with the same full minor degree \(k\) as in its statement. A new result
must improve the quantitative control, rather than claim that the identities
or the contacts are newly supplied.

The existing physical mass-source theorem gives

\[
\left|\frac{Z_{m+z}(\beta)}{Z_m(\beta)}-1\right|
\le\left(1+\frac{|z|}{1+m}\right)^{6N^4}-1.
\tag{7}
\]

Consequently

\[
|z|\le\frac{1+m}{48N^4}
\quad\Longrightarrow\quad
|Z_{m+z}(\beta)|\ge\frac67Z_m(\beta).
\tag{8}
\]

The exact estimate follows from
\((1+1/(48N^4))^{6N^4}\le e^{1/8}<8/7\).
Thus the existence and this scale of the mass disk are already proved.

### The direct signed-measure coupling radius and its loss

For the original Wilson action, \(0\le S_W/4\le12N^4\). Centering this
bounded gauge action and using the absolute-Pfaffian integral gives

\[
\left|
e^{6N^4w}\frac{Z_m(\beta+w)}{Z_m(\beta)}-1
\right|
\le
\frac{Z_{\rm abs}}{Z_m}
\left(e^{6N^4|w|}-1\right).
\tag{9}
\]

This proves a zero-free disk at the explicit radius

\[
|w|\le
\frac1{6N^4}\log\left(1+\frac{Z_m}{2Z_{\rm abs}}\right).
\tag{10}
\]

The sharp signed-mass comparison imported by the prior physical response
theorem states

\[
\log\frac{Z_{\rm abs}}{Z_m}
\le\frac6{1+m}
  +\frac{12N^4\max(0,-m)}{1+m}.
\tag{11}
\]

Substitution supplies the smaller certified radius

\[
\frac1{6N^4}\log\left[
1+\frac12
\exp\left(-\frac6{1+m}
          -\frac{12N^4\max(0,-m)}{1+m}\right)
\right].
\tag{12}
\]

At nonnegative mass this already gives inverse-polynomial control.
Uniformly on the negative part of the fixed signed cap, its certified
radius loses an exponential in \(N^4\). Improving that loss for the actual
physical partition is the relevant new quantitative target.

## 4. A useful next theorem and its acceptance boundary

The coordinating author proposes to use the already proved complete
electric moments with the exact ratio of the full positive kinetic
eigenvalues. All representation labels remain, and the physical Gauss
constraint and thermal period remain unchanged. A successful new theorem
would establish an explicit joint mass/coupling neighborhood of the
original physical partition, with a coupling radius bounded below by an
inverse polynomial in the regulator on the full signed cap.

The proposed method uses the full complex kinetic factor, rather than an
unjustified complex square root. At the fixed real base parameters the
ordinary polar decomposition transports the bounded relative slice density
to the original kinetic-centered transfer. The normal kinetic ratio is
estimated by Schatten Hölder and the positive electric exponential moment.
This keeps the original \(Z_m\) and the complete physical state. The
normalization estimate, if completed, can support all-order source estimates
only after the exact full current word, its contacts and its parameter
dependence are carried through the same trace calculation.

The outline is a promising quantitative supplier. Its actual analytic
proof, unbounded-operator domains, exact trace identity, constants and
source extension still require distinct review of the written result.
This report does not certify an unwritten theorem.

Even an accepted theorem of that scope gives a neighborhood of \(Z_m\),
not a lower bound for \(\delta\). The normalized amplitudes can be
holomorphic while their original determinant vanishes. Polynomial absolute
upper bounds for their derivatives do not control their ratio at a small
determinant, and they do not force a zero of \(P\) in the signed cap.
Equations (1)–(5) already show why even stronger purely analytic upper
bounds cannot select the required critical masses.

The next decisive physical supplier remains one of the following actual
conclusions, with its complete hypotheses established: a determinant
conditioning estimate on the tuning domain; a full physical comparison
that gives the required controlled residual there; or a direct compatible
trajectory construction with that residual and the required source-domain
identification. No new scoring subdivision is proposed to replace them.

## 5. Audit coverage and attribution

This audit checked the current acceptance and obstruction register, the
exact physical sources in the 21-file registry, and the path inventory of
the published scientific tree. It also searched the available cached
Markdown sources for complex-coupling, zero-free and complete-response
statements. No literal file named `complete_source_full_response` was found
in that pinned inventory or those cached sources. This is a bounded source
audit; it does not assert that every unpublished or unmerged contribution
has been inspected.

The author designed the earlier map 1.2 subdivision and implementation;
this role is disclosed and is not represented as an independent review of
that work. The author did not author the PR75 prescription, the compact
weak-coupling theorem, or the prior polynomial full-current response proof.
Their existing authorship and review scope are preserved. The bounded
exponential root-exit family was proposed in collaboration with the
coordinating author `/root`; this audit verifies its displayed finite
bounds, ordered limits and failure on the running family. It is an explicit
logical test, not new physical evidence or a milestone closure.
