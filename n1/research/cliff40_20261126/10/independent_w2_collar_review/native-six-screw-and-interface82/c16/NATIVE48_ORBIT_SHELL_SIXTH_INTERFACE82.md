# C16 actual 81/82 right-side release, strict same-law mixed sign

All four original separator boundary quaternions are fixed at +e0. Starting from the verified 80-odd restriction (including the full jointly integrated 26 distal odds and the true near/detached hinge), release actual q1=(4,7,6,2), then also q2=(3,8,5,1). Both are real remaining interface odds. The original 10 source marks remain; 9 and 8 other right-side odds respectively remain pinned. This is not the full right 90, 168-block, nor the original 48→16 orbit.

The native geometry verifier independently reconstructs all active C1 sets. q1 has just one free neighbor in the existing active field factors, contact (5,7,6,3), through C1=(5,7,6,2). Private fixed link bundles are actual signed F3,+ and F5,−; radial direct term exp(3ku). q2 similarly meets only (3,7,4,1), through C1=(3,8,4,1), with private F3,+ and three F7,+, and same direct exp(3ku). Both contacts are source-free; every local and incident phase is zero. Their native C1 sets are disjoint, so conditional on the old free spins the two new integrals factor exactly. No statistical independence of the old fields, or of the 26-distal law, is used. Neither added coordinate shares an affected C1 with the 26 shell or touches a restored even explicit auxiliary. In the near cap source reconstruction the two actual recipients are nodes 23 and 15.

For each release remove only the corresponding old x-facing F7 from the recipient local product, and insert the true h6 monopole integrated against q's four/two literal private factors and radial direct term. Integrating q orientation against a central exterior is exactly l=0; higher l did not get thrown away as an approximation. Both finite original-polynomial radial integrals have degree at most 48+4*24+24=168. The modified local field has the same old degree24 radial aperture as the excised factor, so all subsequent genuine 125/131 tree/loop quadrature degree checks remain valid. Use the original directed error model conservatively widened per added native factor, and contract the two original hinge endpoint payloads in physical order and same source.

Arithmetic scaling: neither new positive local monopole introduces an extra divide by 256; code explicitly reverses the inherited convenience divisor on that kernel. Physical variable-dependent cap raw units remain 256^(48+13) × 10^225 times the stored joined contraction, with k subtracting 168 times paired value. The exact source-free pre-existing fixed-only factors and natural 26-distal scalar normalization are not part of an asserted absolute Z; both cancel in mixed log_kss. The prior thermal derivative transport is unchanged: conditional on its two true entrance spins, the 26 shell multiplier depends only on shell factors unaffected by either new q. Its physical value/k errors and covariance remain included. Centered score cap 5000 still exceeds the explicit physical field count bound with both added q.

Independent 125/ell10 and 131/ell11 replays for each new cap have all 438 projected and restoration raw windows overlapping. Mask 0 reproduces the original 80 anchor near bank byte-for-byte. Native combined cap54→55→56 mixed log_kss and fully joint restricted production-measure signs (outward decimal):

| Actual free odds | Cap mixed log_kss | True after integrating the 26 distal odds |
|---|---|---|
| 81 | [-9.021612056213,-9.021549038907] | [-9.023339949557,-9.019821145562] |
| 82 | [-9.021612370057,-9.021548725136] | [-9.023343198239,-9.019817896952] |

These are genuine negative same-law signs; they do not resolve a monotonic change versus 80 since intervals overlap. The new q releases have not been proved for alternate separator anchors.

Replay with earlier native anchor packet dependencies:
    python3 make_interface82.py
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_sixth_near_interface82.cpp -framework Accelerate -o /tmp/c16-if82
    for m in 0 1 3; do VECLIB_MAXIMUM_THREADS=1 /tmp/c16-if82 native48_orbit_shell_sixth_4ax_input_125.txt 10 "$m" > "if82-$m-125.csv"; done
    for m in 1 3; do VECLIB_MAXIMUM_THREADS=1 /tmp/c16-if82 native48_orbit_shell_sixth_4ax_input_131.txt 11 "$m" > "if82-$m-131.csv"; done
    python3 native48_orbit_shell_sixth_interface82_exact.py 1
    python3 native48_orbit_shell_sixth_interface82_exact.py 3

Each directed numerical run 2.04–2.50 seconds, worst RSS 83 MB, Mac CPU only. Output if82-joined-1.json / if82-joined-3.json.
