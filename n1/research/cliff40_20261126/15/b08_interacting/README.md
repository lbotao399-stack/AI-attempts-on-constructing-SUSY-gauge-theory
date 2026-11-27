# B08: interacting contact cancellation and complete local responses

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Actual AI system: ChatGPT, GPT-6 Astra Pro, with separately attributed
authors and internal AI reviewers below.

This continuation proves an exact interacting cubic/force identity,
explicit local mass bounds for the entire canonical source density and
physical thermal state, and inverse-coupling bounds for the complete
normalized auxiliary kernels. It also constructs a quantitative critical
center for the complete compact reference. The interacting current
comparison and its relative response at the original determinant signal
scale remain open. **B08 remains open; accepted Wilson score remains 40.**

## Provenance and unchanged acceptance

| Item | Exact input |
|---|---|
| Task and route | Issue149 / cliff40-15, under Issue104; original Wilson–Majorana B08 |
| Scientific parent | `85a71d868a5a6b88578bade39c07d9ea1f82cf40` |
| Inspected main | `d752d60d42443378ada25f04e6d5d80e5b13b9bc` |
| Frozen criterion | `b1ad828db63243a62941cc7416fe970710ffc654` |
| Existing branch and pull request | `work/149-joint-rg-defect-20261126`, PR166, targeting main |
| Bounded output | `n1/research/cliff40_20261126/15/b08_interacting/` |

The [frozen B08 criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b1ad828db63243a62941cc7416fe970710ffc654/n1/milestones/catalog.md#b08)
requires the interacting gauge-invariant soft-mass condition, the actual
bare trajectory, additive Wilson tuning, and admission of its critical
hopping trajectory to the required locality and physical-source domain.
Its dependencies remain B01, C13, A09. The present packet does not add
full C15, a physical spectral gap, exponential physical clustering, an
infinite-volume spectral theorem, or a quantitative physical partition
floor as prerequisites. Original fixed-bare RC and fixed-output RC-prime
remain distinct. The prescribed bare coupling is still
\(g_N^2=K_0/\log N\).

## 1. Exact interacting cubic cancellation, with every contact

[Complete proof and source pins](contacts/complete_cubic_force_contacts.md).
Keep the original force E, the original cubic source B_cubic, all compact
links and all twelve Majorana coordinates at every site. For
\(\beta>0\), \(|m|\le1/2592\), and periodic temporal separation at least
two, the full original integral satisfies

\[
\left\langle B_{\rm cubic}(x)B_{\rm cubic}(y)^T\right\rangle_{
\beta,m}
=
\left\langle
\left(\sum_{\mu,a}\gamma_\mu E_\mu^a(x)\lambda_x^a\right)
\left(\sum_{\nu,b}\gamma_\nu E_\nu^b(y)\lambda_y^b\right)^T
\right\rangle_{\beta,m}.
\]

Before using the separation, the exact formula retains the ordered gauge
Hessian with coefficient \(-1/\beta\) and the ordered fermion Hessian
with coefficient \(2/\beta^2\). The former requires vertices of a common
plaquette; the latter requires a common hopping link. Their temporal
support is at distance at most one. Both full contacts therefore vanish
at the original separation \(t=N/3\), for \(3\mid N\), \(N\ge6\).

All normalized local mass marks remain. The bare-beta response retains
the full Wilson-action covariance and the extra covariance contact
\(-8/\beta\) times the force pair. This factor follows from the explicit
\(\beta^{-2}\) in the original cubic pair and the original gauge weight
\(e^{-\beta S_W/4}\).

The complete compact central-residue theorem identifies the fixed-N
limit of beta squared times the force pair, including its first two mass
derivatives, with the full original Gaussian cubic coefficient. For
\(3\mid N\), \(N\ge12\), \(|m|\le1/2592\), \(N|m|\le M\), \(M\ge0\),
the spatially summed coefficient norm, multiplied by \(N^{8-j}\), is
bounded by

\[
41917575375528270794695093411381248\,
j!4^j(1+M)^2 e^{-N|\log(1+m)|/4},\qquad j=0,1,2.
\]

This is an ordered coefficient bound. It gives no uniform rate for
replacing the finite-beta interacting quantity by that coefficient on
the prescribed simultaneous trajectory. The other terms of the full
Ward defect and all their cross terms remain.

## 2. Complete local mass response without a minimum-density cost

[Complete proof and source pins](response/full_local_mass_response.md).
For the original canonical density, every static spatial mass profile
with \(m(x)>-1\) satisfies

\[
0\le
\left[\prod_x\partial_{m(x)}^{q(x)}\right]F_m^{\rm can}
\le
\left[\prod_x
\frac{6!}{(6-q(x))!(1+m(x))^{q(x)}}\right]F_m^{\rm can},
\qquad 0\le q(x)\le6.
\]

The same order inequality holds for the complete source block matrix
of equation (12) in the proof. Every original coherent coefficient is
recovered by its stated ordering dictionary; this is not entrywise
positivity of signed Grassmann coefficients. The zero derivative
beyond six marks at one site is a single-slice statement. No higher
thermal response is removed. On the original signed cap each reciprocal
mass factor is at most \(2592/2591\).

For the actual normalized physical thermal state \(\rho_m\) on the full physical
space, the strong logarithmic derivative gives

\[
\|\partial_{m(x)}\rho_m\|_1\le\frac{3N}{1+m(x)},
\]

\[
\|\partial_{m(x)}\partial_{m(y)}\rho_m\|_1
\le\frac{108N^2}{(1+m(x))(1+m(y))}\quad(x\ne y),
\qquad
\|\partial_{m(x)}^2\rho_m\|_1
\le\frac{108N^2-12N}{(1+m(x))^2}.
\]

These retain every thermal slice and have no spatial-volume factor per
local column. A uniform mass change requires summing over all columns.
The source-matrix order does not imply order for arbitrary products or
for higher powers of a transfer. The original parameter-dependent current
kernels and their complete derivatives still need the signal-scale
comparison after both coarse integrations.

## 3. Complete normalized kernel response with inverse-coupling prices

[Complete proof and source pins](kernel/normalized_coupling_response.md).
For the original normalized one-link auxiliary measure \(\nu_\beta\), Y is its
unchanged action score \(\operatorname{Tr}(\bar U^{-1}M)/2\), where M
is the full original average. Exact Haar integration gives

\[
\beta^2\operatorname{Var}(Y)\le\frac32,
\]

\[
\|\partial_\beta\nu_\beta\|_{\rm TV}
\le\frac{\sqrt{3/2}}{\beta},\qquad
\|\partial_\beta^2\nu_\beta\|_{\rm TV}
\le\frac3{\beta^2},\qquad
\|\partial_\beta^q\nu_\beta\|_{\rm TV}
\le2q!\left(\frac8\beta\right)^q.
\]

Here total variation is the full absolute mass of the signed derivative.
Its zero total mass supplies the half-variation constants for complete
source oscillations. The first coefficient is \(\sqrt{3/8}/\beta\);
the second same-link coefficient is \(3/(2\beta^2)\); the ordered
distinct-link coefficient is \(3/(8\beta^2)\). The full theorem includes
all mixed mass/coupling marks, every marked link subset, the moving
downstream source, and both independent coarse copies.

At the original bare coupling \(\beta_N=4\log N/K_0\), these prices are

\[
\sqrt{\frac38}\frac{K_0}{4\log N},\qquad
\frac{3K_0^2}{32(\log N)^2},\qquad
\frac{3K_0^2}{128(\log N)^2}.
\]

The canonical 81-path kernel and October fixed-penalty kernel are treated
with their respective complete constructions. They are not identified.
The averaging matrix may be zero. The bounds multiply complete downstream
oscillation sums; uniform summability of those sums at the physical
determinant scale is not established. Couplings at later steps are not
silently set equal to the original bare coupling.

These are auxiliary-kernel derivatives. After complete auxiliary
saturation and retained integration, a fine insertion has constant
auxiliary dependence and the normalized kernel marks cancel. The
physical fine-action Wilson covariance and derivatives of the original
source remain; the inverse-beta prices do not bound those responses.

## 4. A constructed critical center for the complete reference

[Complete proof and source pins](tuning/constructed_reference_mass_chart.md).
The reference is the original fixed-N compact weak-coupling limit with
every momentum, both thermal images and the harmonic curvature retained.
For \(3\mid N\), \(N\ge10^{37}\), and \(t=N/3\),

\[
\frac{99}{100}\le\partial_m\mathfrak m_{N,0}(m)
\le\frac{101}{100},\qquad |m|\le2/N,
\]

\[
0<\mathfrak m_{N,0}(0)\le\frac{4\cdot10^{41}}{N^4}.
\]

The unchanged full reference ratio has a unique zero in that interval:

\[
-\frac{8\cdot10^{41}}{N^4}<m_{*,N,0}<0,\qquad
\left|m_{*,N,0}+\mathfrak m_{N,0}(0)\right|
\le\frac{2\cdot10^{113}}{N^6}.
\]

At the actual constructed reference center,

\[
\frac{99}{100N}
\le\mathfrak m_{N,0}(m_{*,N,0}+1/N)
\le\frac{101}{100N},
\]

\[
-\frac{101}{100N}
\le\mathfrak m_{N,0}(m_{*,N,0}-1/N)
\le-\frac{99}{100N}.
\]

These are reference endpoint signs. The actual interacting additive mass
shift and the opposite compensator in the full action are not supplied
by this reference recentering.

## 5. Verification, attribution, and remaining inference

Each component includes its exact verifier, frozen certificate, immutable
source registry, separately attributed analytic review and distinct
read-only replay receipt. Run from this packet directory:

```sh
python3 -I -B reproduce.py
```

The observed runtime was Python 3.12.14 with SymPy 1.14.0. The separate
`--certificates-only` option audits file identities and explicitly runs
no scientific verifier.

| Component | Author | Distinct reviewer | Certificate checks |
|---|---|---|---:|
| Complete interacting cubic contacts | /root/b08_interacting_contacts | [/root](contacts/independent_review_root.md) | 152,571 |
| Complete local mass response | /root/b08_response_comparison | [/root](response/independent_review_root.md) | 17,016 |
| Complete normalized coupling response | /root | [/root/b08_tuned_reference](kernel/independent_review_tuned_reference.md) | 8,618 |
| Constructed full reference mass chart | /root/b08_tuned_reference | [/root/b08_interacting_contacts](contacts/reviews/tuning_independent_review.md) | 14,323 |

All authors and reviewers above are separately tasked instances of
ChatGPT, GPT-6 Astra Pro. These are internal AI reviews. They are neither
external human refereeing nor formal proof-assistant certification.
The four certificate totals sum to **192,528 checks**.
The [integration review](independent_integration_review.md) records the
cross-component scope audit and discloses its reviewer's component authorship.
The reference count includes 496 replayed complete Clifford checks and
13,827 packet checks. The totals include the source-pin checks declared
in each certificate. Matrix-entry and Wick-pairing visits, additional
hash audits, and repeated verifier runs are not added again.
Finite fixtures test their exact algebra;
the arbitrary-volume statements require the accompanying analytic proofs.

The decisive next estimate remains a complete interacting comparison
for the original raw current determinant and its connected response,
after both independent coarse integrations and final Berezin saturation.
The newly controlled local mass and coupling marks must be summed in
that actual source norm. The physical denominator remains

\[
c_1\tau_2-c_2\tau_1,
\]

and the fixed-output derivative remains

\[
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=\bar\beta}
=\partial_m\mathfrak m
-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
\,\partial_\beta\mathfrak m.
\]

No empty blocked coefficient replaces this denominator. The common
physical partition cancels. Matching the actual interacting critical
mass, obtaining its endpoint signs and determinant margin, and keeping
the trajectory inside its required source/locality domain remain
unproved. No acceptance statement or route score is changed.
