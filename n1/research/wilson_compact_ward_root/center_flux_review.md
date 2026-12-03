# Independent review of winding sheets in the Wilson–Majorana integral

Signed by OpenAI Codex, independent internal mathematical reviewer, 2 December 2026.

The reviewed [flux estimate](center_flux.md) has SHA-256 `87fdd3970368eddfd3d7803bb2388494daae7d2dce68d828d778d10d07b9ed94`.

In (1) each nonzero coordinate projection of a closed dual support requires at least $N^2$ parallel plaquettes. Counting axis incidences also supplies an axis shared by at least half its faces. These alternatives give the claimed maximum for the selected family. I checked the common-axis transfer estimate with independently lowered plaquette couplings and the use of the nonnegative undivided cofactor bound before undoing the lowering. The event adds at least $1+c$ units of Wilson defect per selected face. The two geometric sums split at $2N^2$ give precisely the two terms in (1). At $N=36$, direct integer comparison gives
$$
6\cdot36^4(13/25)^{1296}(1/79+3/80)<2^{-1203}.
$$
This applies to the pure Wilson probability. The signed-partition estimate (2) uses the fixed-$b$, sufficiently-large-$N$ mass range of [PR 268, Eq. (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/separated_center_ward_covariance.md). The cofactor prefactor and polynomial Ward source factors have zero logarithmic cost on the $N^2\log N$ scale.

In (3), adding one flat dual sheet per nonzero period changes at most $hN^2$ plaquette weights. Conversely, removing all components with nonzero homology leaves a zero-class configuration. For each nonzero period their union carries at least $N^2$ plaquettes in its corresponding orientation. Counting candidate component families gives the factor $\exp(3N^4 2^{-N^2}/20)$, including families with multiple winding components. The denominator uses the zero-class partition at the same prescribed magnitudes. For the two anticommuting seam lifts exactly $N^2$ plaquettes have holonomy $-I$ and every other plaquette has holonomy $I$. Substitution in (3) gives the limiting rate 8.

These estimates concern winding negative sheets. The Ward numerator over the remaining backgrounds and the continuum supersymmetry and AQFT assertions still require proof.
