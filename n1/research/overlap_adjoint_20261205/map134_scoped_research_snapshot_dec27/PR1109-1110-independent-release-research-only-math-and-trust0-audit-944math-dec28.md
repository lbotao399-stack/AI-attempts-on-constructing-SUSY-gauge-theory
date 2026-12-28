# Independent research-only release audit (944math, Dec 28)

Verdict: ACCEPT #1109 at 1e3373e6f4b220b43bff84e0ffcabc2e9abbf980 and #1110 at 1b598eade6a5fff00239c78becdca618ba6d9fa6, strictly as research-only proof supplements. Reviewer separate subagent, same model family, not external grade validation. No score.

Exact GitHub fetched content: all eight .lean files import only Mathlib; read all theorem statements/proofs, independently parsed theorem and explicit axiom inventory, no forbidden tokens, no duplicate names. Exact file list:
- #1109 MagneticCocycle947.lean blob ee4ca563b2946eecbbef944a8d31753b3c4fd980: 6 reports
- #1109 MagneticGram947.lean blob 5ff8eee886d80e6db41868b1e3014c4251e9ba7b: 5 reports
- #1109 MagneticPairAlgebra947.lean blob 5664de444edd1309aa48ee73c63e8603496dfe8c: 3 reports
- #1109 MagneticPairIntegral947.lean blob 2de599c2c28def38b77d9d8cfa81d1e392efacac: 2 reports
- #1109 MagneticPositiveProfiles947.lean blob 30de8c5c078e1777dae8f7943896b3e2197062c0: 5 reports
- #1110 MagneticQuaternionLine947.lean blob 5084e2aa7ec29209fc0dc3ef90c37576c25756aa: 2 reports
- #1110 MagneticSchur947.lean blob 01860b28c87383d6953b8ab15c1f8512255b2e10: 3 reports
- #1110 MagneticSpin947.lean blob e8e3ab0a2c992b11c668557b25dcdf357856fef6: 11 reports

Actual #1109 five modules, 21 theorem reports; #1110 three modules, 16. The only shared changed file is research/INDEX.md, each adds exactly one respective directory row (8 and 6 packet files), no assessment/coordination source changes. Root should regenerate index against current main rather than lose either row. Exact verifier and README pins:
- n1/research/mass_gap_magnetic_formal_20261228/README.md: 54bc80624c4498d52e7c16512d1ddaa9b5348ed1
- n1/research/mass_gap_magnetic_formal_20261228/REPLAY.txt: 85852d4a8c96d5b8abef4cd2d28fe72a68e82822
- n1/research/mass_gap_magnetic_formal_20261228/verify.py: b6bb5c6667c45d6cdddc3c46c7309704b6e0cde1
- n1/research/mass_gap_magnetic_reference_20261228/README.md: 36b5e5d220072030b30071665174ad27eddb6ba1
- n1/research/mass_gap_magnetic_reference_20261228/REPLAY.txt: 3f5d950424277c99df763f8daf86dc049a58ab7a
- n1/research/mass_gap_magnetic_reference_20261228/verify.py: 60d1e5ac0e12be201edbb263069afb5941b41bd0

Independent mathematical checks:
- The integer quaternion multiplication is identical to the cited native donor lean/QuaternionSU2Haar.lean blob 15ea46587a46ee5293272f462c3b81d1e737be6e. The two anticommuting units give ordered gamma2^k2 gamma1^k1 multiplier (-1)^(k1 l2); mod four reduction preserves parity. Mod-two bilinear parity is a cocycle. Generic group reframe uses both exact equal multipliers and centrality; it does not construct smooth transition functions.
- Four-real-coordinate Lagrange identity and PSD diagonal/product bounds imply mixed determinant >=0, including degeneracies. Iterated integral uses integrability of all six coordinate functions and the exact 1,1,0,0,0,0 normalized integrals; no implicit Fubini or positivity measure assumption. Continuous section and dense complement suffice to move strict positivity off the diagonal, with normalized total ensuring a positive value. Product torus is nontrivial and preconnected, hence no isolated point. This does not itself produce an actual positive physical pairing.
- Antiunitary pair orthogonality and equal norms follow from conjugate inner product and square -1; Bessel normalization handles zero separately. Exact cross sign <Jv,w>=-conj(<v,Jw>) and sum of four real squares agree with Mathlib inner product convention. No hidden dimensional or completeness assumptions.
- Explicit Spin coordinates agree with gamma2 gamma4 ordinary conjugation: (bar v3,-bar v2,bar v1,-bar v0); exact Clifford square, cross anticommutation, chirality commutation, anti-linearity verified. No claim of actual Landau eigenspinors. Quaternionic line kernel containing nonzero x contains Jx by intertwining and J'0=0; two independent vectors span by finrank 2, contradict nonzero T. Rectangular cokernel dimension 4 uses stated 2-to-6 dimensions and injection.
- Rectangular Schur elimination has correct signs, uses actual complement isomorphism D as input. Stability estimate on epsilon A-epsilon²R under m norm floor and k norm upper bound uses epsilon>0 and epsilon k<m. It supplies neither analytic complement inverse nor norm floor of actual overlap operator.

Both READMEs explicitly exclude smooth/native Landau construction, actual frame normalization/AP transfer, physical moment xi, unconditional mass gap and assessment changes. Verifiers enforce Lean 4.19.0, exact Mathlib pin and manifest dependency Git HEADs, trust 0, no forbidden tokens, all names audited and only standard axioms, nonzero exit/stderr or unexpected report rejects. #1109 verifier opening docstring says three modules but actual map correctly includes five; nonblocking editorial issue. Git HEAD check does not assert pristine worktree; actual fetched-code replay below avoids ambiguity.

Actual independent direct read-only replay in official Lean 4.19 / pinned #1097 Mathlib project at 01:20–01:22 UTC, exact fetched bytes via lake env lean -j1 --trust=0 --stdin separately for all eight modules, one shell set -e, EXIT0. All 37 theorem reports matched exact expected declarations; no unexpected output. Three elementary quaternion equations require no axioms, gamma_cocycle and reframe_double_step only propext, remaining reports use only propext, Classical.choice, Quot.sound. This checks exact released source, not just archived REPLAY.txt.

No external review or grade inference. Signed: 944math.
