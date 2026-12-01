# B09: parity-sector bridge and exact boundary obstruction

Canonical Wilson B09 (weight 1; B02, B05, B08, C16 prerequisites) requires one actual massless/coupling trajectory satisfying locality, sources, positivity or asymptotic positivity, quantum chiral identities and the documented thermal/periodic/whole-space limit. A finite thermal Ward zero is not that trajectory. The proven N=42 bare root uses periodic gauge links with **temporally antiperiodic** Majorana spin structure, positive signed normalization in that regime, and the original full probe. [Original PR158 §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L56) pins this; [the separate B08 bridge](ward_B08_acceptance_shortest_bridge.md) does not remove the actual-history gap.

## A direct boundary transfer identity with the needed source-rescaled statistic

On each actual finite regulator where B02/B05-type transfer is established, let the **same** parity-preserving transfer operator T and physical source A represent thermal trace and periodic parity trace, with fixed orientation. Write Z_e,Z_o for parity partition weights and I_e(A),I_o(A) for the insertion traces including the original seam, shifts, and source-rescaling factors. This is an operator identity when such transfer/source matching is actually proved, not an identification between independently normalized ensembles. Then

$$
 Z_{\rm AP}=Z_e+Z_o,\quad Z_{\rm P}=Z_e-Z_o,\quad
 F_{\rm AP}(A)=\frac{I_e+I_o}{Z_e+Z_o},\quad F_{\rm P}(A)=\frac{I_e-I_o}{Z_e-Z_o}.
$$

With Z_e,Z_o positive define r=Z_o/Z_e and a_i=I_i/Z_i. Exact subtraction yields

$$
 F_{\rm P}(A)-F_{\rm AP}(A)=\frac{2r}{1-r^2}(a_e-a_o),\qquad
 \left|\frac{Z_{\rm P}}{Z_{\rm AP}}\right|=\frac{|1-r|}{1+r}.
$$

Continuity handles a vanishing sector weight using the undivided numerator (2(I_e Z_o-I_o Z_e)). A native-positive **thermal comparison** can transfer positivity of source-rescaled tests only if the actual normalized error above tends to zero (or if an independent periodic positivity proof is supplied). A uniform signed margin (|Z_{\rm P}|/Z_{\rm AP}\ge\eta>0), plus (2|I_e Z_o-I_o Z_e|/Z_{\rm AP}^2=o(\eta)), suffices. If (eta) decays, its rate must be paid; for r→1, an unscaled sector difference tending to zero alone is insufficient. For example, the exact ratio shows that (|a_e-a_o|=o(|1-r|)) suffices in this case, but order (|1-r|) need not. All statistics must carry the actual source dimensions, normalizations and support separation; replacing by positivity of partition functions alone loses the relevant error.

One stand-alone sufficient spectral alternative at a finite regulator: if an even dominant sector ground state has weight at least (\lambda_e^t), odd positive transfer operator norm (\lambda_o<\lambda_e), and (\operatorname{Tr}(T_o)<\infty), then for integer (t\ge1),
$$
 r\le (\operatorname{Tr}T_o/\lambda_e)(\lambda_o/\lambda_e)^{t-1}.
$$
This follows by summing the odd eigenvalues to their t-th powers. Thus a proved spectral suppression can buy parity comparison, provided it beats any source-rescaled sector growth along the **actual ordered limit**. A finite-step negative mass bound or a finite-volume transfer construction does not give this uniform estimate. Degenerate parity ground states can instead make the signed denominator small; the formula makes that issue visible rather than assuming the order of limits.

## Actual finite Wilson configuration: no pointwise thermal-to-periodic denominator floor

Use the **same** flat identity gauge field and m=0. In the periodic spin stencil, completely constant spin/color fields are in the Wilson kernel: every forward/backward shift equals identity, so the massless diagonal 4 is canceled by the sum of the four paired hopping terms. The original periodic Majorana skew matrix is singular and its Pfaffian vanishes. In the antiperiodic thermal stencil the temporal momenta are ((2k+1)\pi/N); the finite free thermal gap is positive, and the original oriented vacuum Pfaffian is positive, as used in [real vacuum matching](ward_vacuum_measure_matching.md). Spatial signs are unchanged. Hence there is no positive **pointwise** periodic/thermal Pfaffian ratio on a domain containing that flat massless background. This is not a lower or upper bound on the signed ensemble denominator, and does not show that the physical periodic limit fails. It rules out carrying the thermal pointwise free floor to the periodic law by changing only the seam.

## Earliest acceptance handoff on this route

1. Actual B08/C16 common history first; then use B02/B05 to pin the same-Hilbert-space A, T and parity trace with correctly normalized source transport.
2. Export one genuine same-history source-rescaled parity-sector comparison plus its periodic normalization reserve, or an independent direct periodic positivity argument. Pin order of finite-volume, thermal circumference, boundary and continuum limits. If the ensemble periodic denominator vanishes at some parameters, those parameters need a corrected physical domain or a separately defined limit rather than a division.
3. Combine with actual cutoff-uniform locality and chiral/Ward identities, not merely their bare finite equations. Nothing here certifies those inputs or changes official score.

The ratio algebra and exact periodic zero-mode mechanism are independently checkable. No claim is made for periodic ensemble normalization or for actual asymptotic parity suppression.
