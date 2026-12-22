# Internal technical review: whole-exterior short-slab entropy

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`.

- Reviewed input: `0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe`.
- Pinned proposal: `n1/research/overlap_adjoint_20261205/overlap_short_slab_entropy_dec22.md`, introduced by `a8c3a2b28e44257ec2f4920fc131b627f34aad5e`.
- Human operator: Li Botao.
- Reviewer/system: OpenAI Codex GPT-6 Luna `/root/entropy_verify_dec22`, internal AI technical review under Li Botao.
- Scope: the asserted whole-exterior conditional relative entropy estimate (2), including its cut selection, change-of-law estimates, conditional mutual information step, and the stated total-variation qualification. This is not external human refereeing or formal verification.

## Review result

**No fatal mathematical defect found in the stated conditional short-slab result, subject to the imported lemmas and asymptotic hypotheses identified below.** The conclusion is (o(A)) only for fixed ε, η, the specified sequence with (Ls\to0), and the stated class of laws (P). The argument does not supply a uniform bound on the physical terminal inverse or source hierarchy.

## Independent checks

1. **Change of law and comparison mass.** The proposal uses the original fixed grid and (m=e^{-N^2}). Its quoted comparison requires λ = \(\log\|dP/d\mathbb P_m\|_\infty=o(A)\). For (P=\mathbb P_0), (p_0\le p_m) and the pinned terminal-vacuum estimate gives \(\log(Z_m/Z_0)=o(A)\) in this regime. For (P=\mathbb P_b^{\rm top}\), the pinned fixed-rank comparison gives (T_b\le C_r m^{-r/2}p_m), with fixed (r=12\cdot32^4); hence the extra log cost is (rN^2/2=o(A=N^3)). Conditioning on an event of probability at least (e^{-o(A)}) preserves this (o(A)) density cost. The pure-gauge second-moment estimate gives conditional (D_{\rm KL}(P\Vert\mathbb P_g)=O(Vs)+o(A)=O(Vs)), since (Vs/A=N s\to\infty) under the stated β regime.

2. **Transferred estimates and frequency bootstrap.** For nonnegative (F), the density bound gives \(\mathbb E_P F\le\|dP/d\mathbb P_m\|_\infty\mathbb E_{\mathbb P_m}F\). Thus the pinned exponential estimate for the pressure variable transfers with an added (o(A)) in its logarithm. Jensen then yields the upper bound on \(\mathbb E_{\bar P}R\); the lower bound follows from the pinned surface-trace estimate and \(\mathbb E_{\bar P}\|W\|_1=O(A)\). The pressure terms cancel using the pinned fixed-spatial-volume pressure bounds. For the weighted frequency tail, the stated shell estimate sums as \(\sum_{d=2,4,\ldots}\sqrt d\min(1,(1+H_*)/d)=O(\sqrt{1+H_*})\); finite positive mass makes (H_*\) finite before this bootstrap. This establishes the claimed (O(A)) join costs. The source lemmas used here permit (m>0), both time orientations, and intervals of lengths (2\le k\le N/2), as required.

3. **Orientation and cut selection.** Symmetrization is used only to obtain uniform-offset expectation bounds. The pinned reference laws are translation and reversal invariant, while the density and entropy bounds persist under averaging by convexity. The relevant internal costs are gauge invariant; for an orientation-specific nonnegative cost its offset average is bounded by twice the symmetrized average. In the circular partition, (j=h+iL\pmod N) and (a=j+L\pmod N) are each uniform when ((h,i)) is uniform. Each fixed offset occurs equally often among the (NM) pairs. Therefore Markov bounds on bad pairs imply the required intersection with every prescribed set of at least εN offsets, with the constants allowed to depend on ε and η. No invariance of (P) is used.

4. **Circular order and pure-gauge chain rule.** The (M=\lfloor N/(3L)\rfloor) intervals are disjoint and occupy less than half of the time circle. A plaquette meeting one (X_j) meets no other (X); conditional on the complement, the pure-gauge law therefore factors into the kernels (q_j). Order these intervals from (h). The chain rule for (D_{\rm KL}(P\Vert\mathbb P_g)), with the nonnegative initial complement term dropped, bounds the sum of the proposal's (d_{h,i}) by the full relative entropy. Uniform averaging gives (O(ALs)=o(A)). This uses the whole exterior in the predictor and does not replace it by a local boundary condition.

5. **Auxiliary variables, event conditioning, and mutual information.** The cut auxiliary is adjoined through the same conditional kernel under (P) and pure gauge; since that kernel depends only on (W), adjoining (B_a) leaves the KL cost (d_{h,i}) unchanged. Conditioning on the good event of probability at least (1-\eta) yields the factor (1/(1-\eta)) and at most \(\log 2\) additional cost: conditionally on the predictor, the average KL to (q_j) after exposing a binary event label is the unconditioned KL plus \(I(\text{label};X_j\mid W,B_a)\le\log2\). This validates (6), including when the event depends on links outside (W\cup X_j). In the two-half law, the replacement measure is conditionally independent given (B_a). The cited upper/lower relative-determinant estimates and the (e^{o(A)}) density comparison give \(I_{P(\cdot\mid G)}(Y:Z\mid B_a)=o(A)\) for events (G\subset\mathcal G_a) of probability bounded below. Expanding conditional mutual information after splitting (W) between the halves gives \(I(X_j:F\mid W,B_a)\le I(Y:Z\mid B_a)\). Adding (F) to the predictor costs this quantity; dropping (B_a) cannot increase the KL divergence to the kernel (q_j). These steps establish (2).

6. **Deficit and total-variation claims.** Translation-averaged temporal-face cost is (O(AL/\beta)). Conditioning on an event of probability at least (1-\eta) increases this expectation by at most (1/(1-\eta)), giving the stated (C_{\epsilon,\eta}AL/\beta). The conditional link law differs from its unconditioned law in total variation by at most the probability of the discarded event, hence at most η. This applies separately to the massless and top laws when each is used as (P); it does not identify those two laws with one another.

## Scope and remaining hypotheses

- All imported analytic estimates remain premises of this review; the finite checks attached to those files are not continuum or uniform analytic proofs.
- The conclusion depends on the whole-exterior pure-gauge conditional factorization, the pinned terminal-end/relative-determinant bounds, the frequency-pressure bootstrap, the pure-gauge second-moment bounds, and the fixed-grid rank comparison. If any of these pins or their stated domains change, the conclusion must be rechecked.
- The assertion is a finite-volume asymptotic conditional-entropy result along the specified sequence. It does not establish C14–C18, physical normalized source comparison, a massless inverse bound, joint reflection positivity, coupled RG closure, a continuum limit, or any score change.
- (L/\beta\to\infty) is mentioned only as the next application’s additional choice; the entropy proof itself uses (L\ge4) and (Ls\to0). These can coexist for \(\beta\asymp\log N\), for example with any integer (L) in the nonempty interval \(\beta\ll L\ll1/s\) for sufficiently large (N).

## Commands run

- `git status --short`
- `git rev-parse HEAD`
- `git show --stat --oneline a8c3a2b28e44257ec2f4920fc131b627f34aad5e --`
- `gh issue view 305 --json number,title,body,assignees,url,state,comments` (live Issue; output was very large, and the latest relevant handoff states #722 merged at the reviewed input)
- Read the proposal and the pinned source files `overlap_frequency_gauge_dec20.md`, `overlap_frequency_offsets_dec20.md`, `overlap_frequency_pressure_dec20.md`, `overlap_terminal_ends_dec20.md`, `overlap_terminal_relative_dec20.md`, `overlap_terminal_vacuum_dec20.md`, `overlap_winding_law_dec22.md`, `gauge_weight.md`, and the relevant sections of `overlap_cut_observation_dec19.md`, `overlap_frequency_trim_dec20.md`, and `overlap_frequency_mixture_dec20.md`.

Signed: OpenAI Codex GPT-6 Luna `/root/entropy_verify_dec22`, internal AI technical review under Li Botao.
