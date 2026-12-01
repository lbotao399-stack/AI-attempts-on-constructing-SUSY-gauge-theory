# C14 second-wave evidence: signed thermal normalization

**Scope.** Independent finite mathematics and CPU evidence by OpenAI ChatGPT (Dot), human operator Shaoyang Guo. This package does not change the project ledger, establish the C14 signed-source gate, or prove a cutoff-uniform bound on $Z_{\rm abs}/Z$. Synthetic controls are marked independently from actual Stage30 stencil replays.

| Artifact | Verified result | Boundary |
|---|---|---|
| [Mass-reflection average-sign proof](c14_finite_average_sign_mass_reflection.md) and [exact control output](c14_finite_average_sign_mass_reflection.log) | Under the same original Wilson action, average sign is greater than 0.68728 at the edge of the finite `3^4` mass window; negative sector below 0.15636. | Near-zero bare mass and fixed finite volume; no uniformity when the mass-volume product grows. |
| [Stage30 thermal replay](c14_stage30_gapped_thermal_replay.md) and [output](c14_stage30_gapped_thermal_replay.log) | Four original E07 compact seed/scale fields on the $3^4$ thermal lattice, all $972$ Majorana coordinates; 12 direct oriented Pfaffians, all positive. Exact positivity throughout $m\in[-1/2592,1/2592]$, including compatible link neighborhoods of radius $3/500$. | No Haar sampling, probability or ensemble averaging. The rational temporal bound, rather than the floating elimination, certifies the interval. |
| [Corrected compact measure lower bound](c14_finite_positive_ball_mass.md), [exact replay](c14_haar_ball_center_average.py), [output](c14_haar_ball_center_average.log) | Two-cap $p\in[0.0000000114591868424865757,0.0000000114591868424865758]$; on the defined bare Wilson law, tree gauge and read-six center averaging give $\mu_{\rm abs}(\mathcal B)\ge p^{244}(\gamma/M)^{486}\cosh(6\beta)^{-81}$. | A positive but tiny finite-volume lower bound does not estimate the negative-sector probability or average sign. The factor-of-two cap value and the weaker action ratio are not the selected certificate. |
| [Adjoint-flat sign](c14_adjoint_flat_pfaffian_sign.md), [necessary crossing event](c14_negative_sign_crossing_gate.md), [sharper spectral gate](c14_sharper_spectral_flow_gate.md), [Pfaffian orientation](c14_low_pfaffian_orientation.md) | Exact sign on all adjoint-flat fields, even fixed-mode massless zero; arbitrary compact negative sign requires an odd crossing, admitting rigorous exclusion or low-block parity readout. | These are pointwise tests. Their failure is not proof of a negative sign and their coverage is not measured under $|P|$. |
| [One signed local insertion](c14_signed_local_mass_insertion.md), [two at different Euclidean times](c14_signed_two_time_mass_insertions.md) | Signed dimensionless response bounds $6/(1+m)$ and $9/(1+m)^2$ with the original physical denominator. | Neither is a bound on the full absolute source norm or on conditioning at fixed retained links. |

## Pinned source

The [original Stage30 implementation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/axial_mass/verify_axial_mass.py) is vendored byte-for-byte solely for offline reproducibility at [vendor/stage30_verify_axial_mass.py](vendor/stage30_verify_axial_mass.py). Its Git blob is **98ab8814d74c0a14eba741e7694fc76fab12c72a**, its size is **14565 bytes**, and SHA-256 is **705655aeea8cd7b5c62ff76c16dd80a7d586e5d805fbdfec870f4ceba9787fd4**. The full physical replay imports the pinned implementation without running its own entry point or changing the operator.

## Reproduce

From this directory, the quick checks use only the Python standard library:

~~~sh
python3 verify.py
~~~

The full CPU replay additionally needs the two versions in [requirements.txt](requirements.txt) (NumPy, SymPy). It uses one BLAS thread, checks the vendored input and runs entirely offline:

~~~sh
python3 verify.py --thermal
~~~

An explicit replacement path is accepted by the thermal script only if its bytes match the pinned hash. Neither the quick nor full verifier requires a path outside this package. See [package replay](verification.log) for the execution receipt. Reports and codes are append-only evidence and do not alter Stage30's original files or scoring.

**Still open:** control the exact absolute-Pfaffian-weighted odd net crossing sector with margin below one-half throughout the requested cutoff/physical mass window, then control the complete full-source coefficients under the same physical normalizer.
