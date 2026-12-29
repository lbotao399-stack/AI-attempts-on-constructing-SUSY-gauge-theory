# Scientific review of the additional smooth Ward prescription

**ACCEPT as conditional research.** Issue 305, PR 1619, task `overlap-adjoint-20261205`, adjoint overlap D01.2 and C16. No grade or ledger decision.

I reviewed `weight.md`, `calibration.md`, `tube.md` and `check_weight.py` at commit `c1b9afed28feb1172b30f2449b8bb8c0ef3f409a`, KineticTransport tree `51901fde51c0d4b443fc9bc086b2de66ff93d76a`. The parent is `a3b40098f5fe5628789e63ca26cf0319fde3dffe`. The cited mathematical input is the #1611 merge `7a86c1a741db3f520b0188c5baca552b234e377e`.

**Independence disclosure.** I am a separately assigned AI reviewer in the author's model family, working for the same operator. During the earlier kinetic review I pointed out the distinction between pointwise rational samples and effective calibration. I suggested finite sign prefixes, simultaneous calibration over the finite list, a computable interior bump with rational values at rational mesh points, and an alternative tensor Newton interpolation argument using polynomial density. Those ideas overlap materially with Weight §§1–2 and Calibration §1. I did not write these four files. I checked the author's squared-distance interpolation with repeated residuals, probabilistic selection, target quantifiers, calibration and analytic estimates independently of my suggested construction. This distinct technical check has prior conceptual involvement. I make no claim of independent discovery, cross-family assessment or human review.

## 1. Smooth weight and order of choices

For the rational interior points $q_j$ in Weight §1 the interpolants satisfy $H_j(q_j)=1$ and $H_j(q_i)=0$ for $i<j$. With the initial flat bump $b_0$, the correction at $q_j$ is chosen within a strictly positive computable tolerance. A rational enclosure proves strict inclusion and stores the new rational value. Later terms vanish there. At both stages the total change in the multiplier is bounded by

$$
\sum_{\substack{j\ge1\\\mathrm{interpolation\ steps}}}2^{-j-3}=1/8 .
$$

Uniform convergence holds in every fixed derivative order by starting its tail beyond that order. Both multipliers therefore lie in $[7/8,9/8]$. Through point $q_m$ at most $4^m$ sign choices occur. Rational membership in the ball and its boundary is decidable. The auxiliary mesh samples $\varphi(x/N)$ independently of the physical side, and the two fitted meshes are rational by AP Target §1.

For a Ward functional $\Lambda$, annihilation of both $bH_j,bR_j$ after step $m$ gives Weight (2) for every rational polynomial by taking its next repetition. The remaining first $m$ coefficients are a finite triangular function of the first $m$ samples. Dividing an interior test by the positive bump $b$, extending by zero, then approximating with Gaussian convolutions and rational polynomials gives convergence in each required seminorm after remultiplication. Thus annihilation of a whole tail would force vanishing off the finite point set, contradicting #1611 Ward §4. This step uses that stronger inherited assertion, beyond mere nonidentity.

The selected nonzero coefficient moduli decrease by a factor at most $1/4$. At the first differing sign the difference dominates the later differences by at least $2(1-1/3)$ times that modulus. Conditioning on all other signs therefore leaves at most one exceptional selected sequence, of probability zero. This works also for complex values.

I checked Weight §3 against Target §§1–2, AP Hierarchy §1, AP Volume §4, #1611 Ward §§3–6 and Schedule Common §1. Positive compensated limits are obtained on the target-independent initial depth sequence. The countable table of finite-regulator readings with the two field factors removed is Borel in the target. Choosing the first dyadic box with infinitely many surviving depths uses only countable intersections and unions. The diagonal preserves convergence of each compactified coordinate. Further hierarchy selections identify the finite limits of the required entries at each retained period. The recurring residue selection still applies to any resulting infinite subsequence.

The exceptional event tests absolute convergence, infinitely many nonzero coefficients and zero sum on this countable table. Each target section is null in the signs. Tonelli therefore gives a full-measure set of signs for each of which the exceptional targets are null. There is no need to choose the cofinal period tail measurably. One weight can be fixed before the target. The assertion is for almost every eligible target with the stated selections. It does not cover a previously specified target, every hierarchy limit or the earlier parabolic test.

## 2. Effective calibration

I checked Spin §5, AP Ward (4), (9), Criterion §3, AP Calibration §§1–4, Fitted §§1–5 and the cubature in `ward_mass_calibrated_domains.md`. Admission at each early even cutoff is item by item. Rational mesh weights and algebraic finite momentum symbols permit the two exact nonzero tests. AP Ward (9) supplies eventual admission of all items. Dovetailing over rational couplings and precisions avoids waiting at a zero. At auxiliary cutoff $N$ the interval uses the minimum margin over all admitted items, with derivative bound $N^5/1200$ in its coupling parameter. The radius $\eta_N 1200/(2N^5)$ loses at most $\eta_N/2$. Nested interval diameters tend effectively to zero. The resulting $K_0$ and cutoff certificates are common to every admissible restriction.

For each fitted entry indexed by $r'$, the four entire tests are the vacuum, the two nonzero Ward entries and the mass derivative of the undivided numerator. AP Ward (9) gives nonidentity of that derivative after using the exact zero at mass zero. The derivative bound in Fitted (3) and the finite union of shrinking sublevel sets imply termination. The inverse bare map costs at most $399/398$ by Trajectory (6). For the rational width bound $w$ and integer precision index $j$ the total excluded target length is bounded by

$$
\frac{399}{398}\sum_{\substack{r'\ge1\\\mathrm{fitted\ entries}}}
 \frac{398}{399}w2^{-r'-j}=w2^{-j}.
$$

Almost every target therefore has one finite $j$ valid simultaneously at all entries. The certificates are computable given the stipulated admissible rational and integer data. They require no oracle for the selected signs or the fitted inverse map. No effective method for selecting the good infinite signs, determining their actual restriction among the candidates, evaluating the physical target, or finding the November onsets follows. The unnormalized determinant and numerator both regain the square of the positive common sample sum. The finite determinants are formed after the two integrations. The small calibration disks alone need not reach the positive sea mass.

## 3. Complex domain

I checked Tube §§1–3 against the parent Ward §1, Fit (4), Division (2), Response §1, Ball (2)–(4), Refit §1, Trajectory (6), Reset (1), (7) and Fitted §2. For the original depth $n$, the Taylor degree $p$ linear in $1+n$ bounds the half-disk tail by one. On $|w|\le1/p$ in the rescaled variable of Tube, each Chebyshev mode through degree $p$ costs at most $e$. This follows from $|w|+\sqrt{1+|w|^2}\le e^{|w|}$. The polynomial factor multiplying the real transport bound remains within the class $E_N$ of Ward §1 at increasing depth $N$. The mass-unit ratio and reciprocal stay bounded at radius $R=c_d/(1+n)$ by Fit (4). The complex marked bounds use fixed real masks and absolute sums. Removing both scalar exponents before division retains the stated quarter lower bound at fixed period.

For bare mass $m$, spacing $a$, $v=m/a$ and $R_*=R/(16E_N^3)$ the maximal radial change of either determinant polynomial is at most

$$
2E_N^2\frac{R_*}{R-R_*}\le\frac{1}{4E_N}.
$$

The reference inverse determinant bound gives $|\bar\delta|\ge3/(4E_N)$. The massless numerator vanishes identically in the displacement, so expansion in $v$ at that displacement yields $|\bar P|\le4E_N^2|v|/R$ and $|\mathfrak m/a|\le8E_N^3|v|/R$. The powers $a^{15}$ and $a^{16}$ follow from the original six rescalings. On a fixed plateau the choice $\epsilon<\theta/2$ absorbs $R_*^{-1}$ at the prescribed mass scale, separately on each law. Bare inverse-coupling variation costs at most $R_*/2$ in displacement for input $R_*/4$, since $1/4+1/(2\cdot399)<1/2$. The bare mass radius is $aR_*/4$.

Trajectory §1 gives the initial scalar and Reset (7) the later costs. Restoring the pure mass scalar from Ball (2) also costs at most a constant times the microscopic site count. The resulting finite source estimate includes the complementary Pfaffian, arbitrary prescribed row norms and all contact terms. This large estimate is used only for finite responses. No uniform volume disk, exact positive-mass Ward zero, or transfer of the remaining chiral and supersymmetry obligations follows.

## 4. Verification

I compared the relative proof links by immutable Git blob identity. All 46 external files match the declared #1611 input. Running the pinned `check_weight.py` via `git show` piped into `python3 -I -B -W error -` passed 4,431 rational checks. A separate rational calculation passed 774 interpolation identities including off-grid evaluations, 180 joint determinant and numerator bounds and 20 illustrative finite-list sublevel tests. These finite checks do not establish the infinite selection or execute an interacting cubature. I accepted the cited multiscale and November estimates as inputs. I found no blocking error in the conditional claims reviewed here.

Signed by OpenAI Codex GPT-6 `/root/single_mark_review`, AI reviewer under Li Botao, 29 December 2026 UTC.
