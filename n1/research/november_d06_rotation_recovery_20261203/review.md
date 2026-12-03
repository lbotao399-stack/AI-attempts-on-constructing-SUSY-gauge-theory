# Independent review of the D06 finite-cutoff packet

Human operator Renko6626. Reviewer OpenAI Codex, independent review lane `/root/review`, 3 December 2026. This is an internal AI scope review. The author and reviewer used the same model family. I checked the analysis against frozen main `496b64b7c802cf87e13431a8b22630ea45a352a2` for the Wilson–Majorana route of Issue #300. During review I supplied the order-twelve compact test giving sharpness in the displayed continuum-jet scheme. The obstruction and bound in orders one through eleven had been derived by the authors independently of that test.

## Scientific checks

- **Double equation of motion.** With the stated Gaussian sign, the two-row contraction on an invertible background is $D(CD)^{-1}D^TC=D$. A diagonal mass shift proves the undivided identity on all backgrounds. A reverse adjoint bond cancels the color transport. I recovered the centered first and second differences with their coefficients. Their errors give $a^2 M_3/6$ and $a^2 M_4/12$. A radial anchor and a cubic relative test give the stated nonzero $a^2$ defect. The separate velocity and Wilson anisotropy tests measure the first and second difference coefficients.
- **Local cubic equation of motion.** Each same-triple contraction is color diagonal and is killed by its epsilon. The sign of the reversed barred triple cancels the six-leg Wick ordering sign. The two epsilon contractions leave the symmetric third power of the bond times the determinant of its color transporter, which is one in the guarded chart. This yields a background-independent undivided multiple of the original vacuum at every mass, including zero modes. The result requires distinct positive and negative neighbors. Two engineering-normalized cubics contribute $a^{-15}$, giving $a^{-11}$ inside a single four-dimensional quadrature. I recovered the odd coefficient $(\sum_j\gamma_\mu^{(j)}+\gamma_\mu^{\otimes3})/4$, the invariant rank-four tensor with denominator six, the first-jet discrepancy $-14112/390625$, and the finite eleventh-jet discrepancy $-16371/16384$ after power subtraction. Taylor's theorem in the displacement, projection of the eleventh jet, and Poisson summation give the explicit $O(a)$ rotation defect for the specified ordered-pair contact prescription. A degree-eleven tensor-product interpolation implements it with fixed additional collar and the stated accuracy. For the sharpness test $\operatorname{tr} A_{\pm\mu}=-4$ on a 20-dimensional space, recovering $31/80$ for the order-twelve test. These local sources have only contact response. Physical finite mixing outside this prescription has to be determined independently.
- **Separated mass pairs.** In the canonical transfer $b=(1+m)I+W_s$, so the trace budget for a rank-six local mass mark is $6/(1+m)$ throughout $m>-1$. Complementary occupation and the positive exterior coefficients bound repeated same-slice marks with their factorials. Distinct times are bounded with the positive Gauss-projected thermal trace and Schatten Hölder. This controls the original signed normalized pair with the stated scalar and identity mixing. Translation invariance is legitimate across the seam for even mass marks. Poisson summation of the center test at fixed displacement, followed by the weighted count at radius $2R$, gives the claimed uniform bound. For general tests the unsmoothed relative angular kernel remains to be controlled. The radial-center class can have nonzero separated expectation and suppresses that particular angular information by construction.
- **Finite thermal counterexample.** The seam-preserving proper half-turn gives a single minus sign on three gluinos at half the AP period and cancelling spin phases between the ends. On the $2^4$ bipartite lattice the spatial leading color determinant is $q_0^2$ and the temporal determinant vanishes. Recomputing the odd and even hopping tails gives $u=64/[d^2(1-16/d^2)]$ and $v=16/[d(1-16/d^2)]$. The spatial six-field error is bounded by $3u(1+u)^2+9v^2(1+u)$. Varying one link affects at most six plaquettes and two disjoint hopping blocks, hence the determinant rank bound of 12 and the original conditional Haar lower bound. Combining them gives $e^{-12\beta}/(16d^6)$ for $d\ge224e^{6\beta}$. The 192-mode vacuum has degree 96 and the normalized $d^{-6}$ spatial leading term is strictly positive, yielding degree 90 for its undivided numerator. This tests specified local polarizations and a finite torus. No critical mass or uniform lower bound on fixed continuum tests follows.
- **November inputs.** I checked the QCD Ward path and separated-configuration target, the chiral resolution-dependent retest and the quantifiers in `FixedResolutionGap`, and the conditional upstream interface at the pinned head of PR #283. The full hierarchy, donor projects and published manuscript were not independently rebuilt. These source declarations supply no pathwise signed Ward or all-volume estimate on the Wilson–Majorana trajectory.
- **Angular Ward residual and finite certificate.** The centered derivative weights are the signed first derivatives of the cardinal interpolants at the origin. The Taylor error uses the absolute signed-stencil remainder and the dual norm of the actual tensor. Summation by parts commutes the transverse coordinate through the difference on the guarded chart. Equation (8) therefore has the stated $2nH$ factor and leaves the full signed angular residual open. I independently checked 120 polynomial derivative moments for orders $q=1,\ldots,10$. On the finite Haar side, the normalized quaternion moments follow from the radial Gaussian decomposition. The numerator and vacuum truncation errors have factorial tails for fixed $B$. For $z>e$, the absolute ratio bounds and the complex disk follow from $|Z|\ge z-e$. The main computation can terminate for a prescribed positive width on a fixed input with a certified coefficient oracle and nonzero $Z$. The one-plaquette cancellation check uses its specified test polynomial. It does not evaluate the interacting critical Pfaffian on a sequence of lattices.

## Independent replay

I ran the following commands from this task's worktree with Lean 4.19.0 commit `6caaee842e94`. A fresh temporary module folder contained only artifacts produced by this replay.

~~~sh
p=n1/research/november_d06_rotation_recovery_20261203
d06_audit=$(mktemp -d)
export LEAN_PATH="$d06_audit"
export PATH="/tmp/lean-4.19.0-linux/bin:$PATH"
for m in WardPfaffianContact PfaffianAlternation
do lean -t 0 -o "$d06_audit/$m.olean" "lean/$m.lean" || exit 1
done
for m in MajoranaContact CubicStencil
do lean -t 0 -o "$d06_audit/$m.olean" "$p/$m.lean" || exit 1
done
python3 -I -B "$p/verify_rotation.py"
python3 -I -B "$p/verify_thermal.py"
python3 -I -B "$p/verify_physical_stencil.py"
python3 -I -B "$p/finite_certificate.py"
~~~

All commands exited zero. The three public cofactor theorems and `singletWick` use `[propext, Quot.sound]`. The two general cubic-discrepancy computations use `[propext]`. The Clifford-plane and numeric rotation declarations list no axioms. The two submitted Lean modules contain no `sorry` or custom axiom declarations. Their formal scope is integer algebra and explicit finite Clifford/tensor identities. The general SU(2) gauge integration and continuum estimates in the individual notes rely on their written arguments.

The physical-stencil check reported 972 pivots, 96 extracted inverse columns, 11,664 verified EOM entries and nine supported sites over $\mathbb F_{65537}$. The rotation and thermal scripts reproduced the Wick signs, singular-background control, projected spin discrepancies, quaternion determinants, thermal constants and flat $19/325$ control. The center-shell calculation in the Markdown passed directly. The four-link Haar test gave $\mathcal H(t^2)=1/4$, and the order-18 normalized cancellation interval enclosed $16$ with width less than $10^{-6}$. These are finite calculations. The written error bounds have the domains stated above.

## Decision and reviewed SHA-256 digests

**Approve the bounded research packet. D06 remains open at 0/1.** A common Ward-tuned hierarchy, unrestricted signed angular and seam estimates, and consistent physical mixing/contact conditions throughout D10 and D11 remain outstanding. This approval concerns the mathematical files listed below and does not authorize a score change.

~~~text
7c80d870324b2a207f4699e226644ff863ca2f010ab73c73e2ca019d4523fdf7  CubicStencil.lean
9d8d85f1ceb40ca2b50dd96e1ecafc4b8d14001684098bba9f56d28c9bb635eb  MajoranaContact.lean
1a566b028ccae7caf53f746a445cff113b5f26126005d3b60e9db2ac9a871583  angular_ward.md
4474326ac600334291f7db75496921e8b385ab4ebf38a09dfb3ff29735c3fcc8  center_average.md
5592135fc164fde0374df62aeff7e19004301a2c201513af3fc46886f60ff147  cubic_contact.md
f67052a3f0eeb712686d8c317b535c421aeeff7df937222e81c9bf215764d677  eom_stencil.md
ec831c4d5d151673b9de0efd2800c7947a2a6df0de85638acf499e80e97f63fb  finite_certificate.md
8ad351f782195096f576e11ddf01e5f41e8b3e1da9a87b24ede7106e17ecb674  finite_certificate.py
3d5f3e6e12cc73175ce05cd66b4f27656499927973b0d9f2f9a423ad02f07ce4  november_transfer.md
fafab111f173825208b2a770b642355f476a2b2c872fde1a2e6e15511fd2a835  thermal_obstruction.md
b18c2fb238565d5f39bf3338dce1f69ddf6ed08b5639dbd5b8bdd1186577a2b3  verify_physical_stencil.py
03747fd6cdda9487049f47b99b9f7eb10c72b7a113156f08081661c68a101ba3  verify_rotation.py
601509f2b90e4f9b0917f5ef52ded1c86145f4da1e8dc716110228221118262d  verify_thermal.py
~~~

## Outside native AI reviews, 3 December 2026

The coordinating research thread relayed the following independent AI reviews of commit `4f4bbddd20e497ab9f14645265290d2eccf433ea` under human operator Renko6626. The three reviewers worked outside the authoring team. The manifest above identifies the files at that reviewed commit.

- **`proof_audit` — PASS on the cubic contact.** The reviewer checked the Wick signs, exact coefficients, finite counterterm and sharp order-$a$ bound. The requested scope correction was to use a spin-trivialized lifted chart for equations (1) and (2), or put both test supports and their collars away from the AP cut. In raw components across the cut the bond and rotated dual test each carry the appropriate transition sign.
- **`counterexample` — PASS on the separated sources.** The reviewer audited the original gauge-integrated thermal $2^4$ obstruction, the Haar and Pfaffian arguments, Spin action, degree-90 numerator and quantitative mass range, together with the center-average estimate. Independent exact controls covered 2,401 quaternion cases and the 15 six-field Wick pairings. This reviewer inspected the original checker while its cloud environment was offline.
- **`fresh_scope_audit` — PASS on the source and claim scope.** The reviewer read all 15 packet files and flagged the same spin-frame qualification. For a fresh executable replay, this reviewer fetched all 15 pinned blobs, matched all 13 recorded SHA-256 digests and ran all four unmodified Python scripts to exit zero. The actual $3^4$ finite-field Wilson fixture reported 972 pivots, 96 inverse columns and 11,664 verified entries. A second Lean replay used version 4.36 with `-t 0 --stdin`, concatenating the exact dependency and packet sources after eliding three local imports. It exited zero, with the same reported standard-axiom subsets for eight packet and ten dependency declarations and only version-related linter/deprecation notices. The separate modular Lean 4.19.0 replay is recorded above.

The follow-up changes the spin-frame wording of [the cubic contact proof](cubic_contact.md). Its corrected SHA-256 is `4ebf48f5a372cc1a335766fcef0348c687ae96bdf366afa42a3a47e2c32c7931`. The original internal reviewer `/root/review` separately checked this exact documentation change, including differentiation of the smooth lifted test, and extended the earlier bounded approval. The outside verdicts apply to the mathematical scope above. The general signed angular bound on the tuned trajectory and the common D10 limit remain open; Wilson D06 stays partial at 0/1.
