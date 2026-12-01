# Exact finite-volume Ward-root certificates

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
delegated agent milestone_route_audit.
24 November 2026 (America/Los_Angeles). Bounded work related to Issues 15
and 78; no changes to their existing owners or branches.

The [proof](proof.md) gives an exact certificate for a simple zero of the
complete six-amplitude Ward quotient. All-link SU(2) Haar moments,
complementary Majorana Pfaffians, coefficient-error bounds and Bernstein
interval tests are retained. A fixed common multiplier makes the explicit
coupling-continuation bound valid throughout its certified interval.

The [engine](certify_ward_root.py) takes correctly compiled real rational
scalar-channel integrands. It does not compile a Wilson lattice or discard
imaginary spinor-channel terms. Such a compiler, including its reality
justification and every source term, remains a physical input obligation.

## Executed exact result

Run from this directory with Python 3 and SymPy installed:

```sh
python3 -I -B verify_certificate.py
```

The [replay](verify_certificate.py) and [certificate](certificate.json)
use one complete SU(2) Haar variable and twelve Majorana coordinates.
All 4,096 source subsets are checked, including full saturation.
This is an auxiliary algebraic control; no four-dimensional physical
Wilson-period certificate has been executed.

| Certified quantity | Exact result |
|---|---|
| Entire mass interval | `[-1/4096, 0]` |
| Mass-derivative lower bound | `1/2` |
| Coupling center in beta | `1` |
| Sign-preserving beta interval | `[511/512, 513/512]` |
| Root enclosure at the center | `[-2014891/34359738368, -4029781/68719476736]` |
| Root enclosure width | `1/68719476736` |
| Exponential tail bound | `2/853421690463890625` |
| Full-interval and endpoint sign conditions | `34` |
| Extra beta-floor control | floor `1023/1024`, radius `1/2048` |

An independent positive Haar series and symbolic differentiation check the
complete quotient. The replay also rejects two false positives: correct
endpoint signs with an interior negative derivative, and a denominator
vanishing inside the mass interval.

## Positive common domain and remaining obligation

If the strict fixed-period leading conditions of pinned PR81 hold, a fair
search eventually finds a finite root certificate. The ordered root
interval `[-M/N^4,0]` lies in the actual original-Wilson signed-source
window `[-1/(54*N^2),0]` exactly when `N^2 >= 54*M`.
Restricting the coupling search to `0 < g < g_*(N)/2` preserves that
conditional termination. The beta-floor option keeps the whole certified
neighborhood inside the source domain. For `N >= 9`, the same mass
interval also belongs to the thermal and unrestricted first-block domains.

This establishes a finite-volume composition theorem. The source constant
still depends on the original volume, and no common physically rescaled
source hierarchy or full renormalized mass trajectory is proved. B08
remains open; this packet assigns no milestone points.

Immutable remote pins and archived inputs are recorded in
[sources_manifest.json](sources_manifest.json). Final deliverable hashes
are in [verification_manifest.json](verification_manifest.json).
The [independent mathematical review](independent_review.md) accepts the
certificate method, executed auxiliary control and conditional finite-volume
composition at their stated scope. It preserves the physical compiler,
reality, fixed-period leading-condition and execution obligations, with
no B08 completion claim.
