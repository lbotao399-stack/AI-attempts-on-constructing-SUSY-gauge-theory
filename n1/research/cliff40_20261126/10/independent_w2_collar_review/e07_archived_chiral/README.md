# Original same-site chiral response: quantified no-solve inequalities
Input: original archive U700050 exact normalized dyadic readback, N6 AP, source origin0, center m=-1/5184. Shared #160 anchor NPZ 7953ccdc… contains exact stored binary64 point columns, X. Existing directed #160 whole.json bound r≤2.999e−12 and native holonomy sigma_min≥5/7776 give ||X−X*||_F≤4.6640448e−9. No solve or new field is introduced.

Let G=G00 be full original selected 12×12 Dirac inverse at source site0. Since site0 is retained it is exactly the corresponding inverse subblock of the true retained Schur (before or after the extra t3 determinant elimination with row transport). Γ5-Hermiticity implies in a normalized chiral basis G=[A M;−M† B]. Positive Re D gives Re D^-1=D^-†(Re D)D^-1 ≻0, thus A,B≫0. Native J=(CΓ5)^−1 K commutes with Γ5 and H=Γ5 D; it then commutes with D and the retained inverse. A real color-frame selector preserves J. Because the chiral spin sector is dimension2 for one color, each of the two Hermitian diagonal blocks in that fixed-color frame is scalar aI_2 or bI_2, and M†M=ρ²I_2 as another Hermitian J-commuting matrix. This is allowed same-source chiral compression, not a demonstration of actual isolated low eigenpairs.

At full spincolor level (both chiral dimensions6), exact same-site compressed determinant identity:
  det G/(det A det B)=det(I+R),
  R=B^−1/2 M†A^−1 M B^−1/2 ≥0.
Trace R lies between ||M||_F²/(λmax(A)λmax(B)) and ||M||_F²/(λmin(A)λmin(B)). If the latter T is <1, determinant ratio is between 1+lower and 1/(1−T) (elementary eigenvalue product and exp(T)≤1/(1−T)). This ratio and Tr A/Tr B are invariant under the actual same-site adjoint gauge conjugation. They measure a finite positivity/mixing response without needing det of the full retained matrix. For one frozen real color frame, the corresponding determinant ratio is exactly (1+ρ²/(ab))². These selected-color results by themselves are not gauge invariant and must not be pooled as if independent. No arbitrary source or physical scaling fits were performed.

Checker verifies archived and original source pins, reconstructs normalized chiral projection of X from exact rational binary64 entries (the two 1/sqrt2 factors give exact 1/2), applies Hermitian projection contractively under e=bound, uses rowwise Gershgorin for actual positive chiral spectra and exact integer sqrt brackets for stored mixed Frobenius norm. Directed display contains the certified ratios. The two invariants move in different directions: determinant ratio >1, normalized chiral trace ratio <1. This behavior cannot be recovered from a full determinant sign or a few scalar Ward projections alone.

Pf+: prior sign on this same field and oriented positive exterior imply a raw component from two-fermion normalization is cofactor/Pf on the identical field. This preserves the sign of a real component, and any common nonzero Pf scalar cancels in homogeneous normalized ratios; the positivity is important only to its orientation, not to a global signed measure. Neither det G nor ratios equal the retained 5196-coordinate Pf magnitude/sign. No coherent Hilbert-adjoint Gram, conditioned moments, physical J−cB coefficient or continuum result.

Replay: python -B -W error check.py --native-dir PATH/untouched_upstream_53_sources --anchors PATH/shared_anchors.npz


Portable anchor: `../b08_archive_recovery/near_zero/pointwise/anchors.npz`
from #160 commit `1d0f4aefa914944a9e4d5740b72611140eeb33c7`
(Git blob `9135458e294623455507a12ec970e2c425380bfa`). The frozen #53 upstream
source verifier requires the matching three module hashes in check.py.
The complete output was replayed byte-for-byte on the original cached columns.
