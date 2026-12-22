# Technical review: overlap volume sewing and sources

**Verdict: PASS, under the stated hypotheses of the cited prior proofs.** I found no exponent-transfer, probability-normalization, or saturated-field obstruction in the two reviewed notes. This review concerns the technical estimates in `overlap_volume_sewing_dec22.md` and `overlap_volume_sources_dec22.md` at proof commit `b0376d92a2d7ccc180329311510137936e2aa539`, with `overlap_transmitted_volume_dec22.md` and `overlap_volume_frames_dec22.md` at `e6a0d959bcaab9ef82cb34030d0ef55070dda1c5` as inputs, and the source hypotheses on `f1d2229aea608c31401b9824261b5773cb3241a9`.

The scale transfer is exact. With $u_0^2=\log\beta/\beta$ and $\tau=u_0^{4/7}$,

$$
u_0^4=\tau^7,\qquad d=\lceil\tau^{-4}\rceil,\qquad
 d u_0^4\le\tau^3+\tau^7\le2\tau^3\quad(0<\tau\le1).
$$

The fourth-power frame estimate transfers to the advertised cost because

$$
(1+\log(1/\tau))\left(u_0^2+\frac{u_0^4}{\tau^2}\right)
=(1+\log(1/\tau))(\tau^{7/2}+\tau^5)\le C\tau^3.
$$

The transmitted-volume dyadic sums have the required scale: the low spectral count is $A d u_0^4\le2A\tau^3$; the resolvent trace and high-band logarithmic sums cost $CAd\tau^4\le C A$. After division by $h\asymp\tau^{-3}$ in the exceptional-rank estimate, this contributes $O(A\tau^3)$. The saturated low-space determinant term obeys

$$
(1+h)\,\mathbb E_\rho r_I\le C\tau^{-3} A d u_0^4\le C A,
$$

since $h\asymp\tau d\asymp\tau^{-3}$. Thus the stated expected source test $\mathbb E_\rho J_I\le CA$, followed by a $C\tau^3J_I$ exceptional-rank bound, has consistent exponents. In the frame comparison, $u_0^2=\tau^{7/2}$ and $u_0^4/\tau^2=\tau^5$; the logarithm is absorbed by $\tau^{1/2}(1+\log(1/\tau))\le C$.

For the source estimate, $H=A\tau^3=A(\log\beta/\beta)^{6/7}$, and $T=1+\log(A/H)$ is comparable to $1+(6/7)\log(\beta/\log\beta)$ under the stated compact bounds on $\beta/\log N$. Hence $HT=a$ up to the displayed constant convention. The zero-to-positive mass comparison uses the same restricted half measure and the same mass-independent symbols; its two self-weight factors each contribute the stated $e^{-1/2}$. The rank comparison is

$$
p'\le(1+B^2)^{r/2}p_0^{[r]}\le(1+B^2)^{r/2}m^{-r/2}p_m,
$$

where the last inequality follows slotwise from $\sigma_j(D_m)^2=m^2+(1-m^2)\sigma_j(D)^2\ge m^2$. The all-source statement in (2) keeps $r\le N^2$; its exceptional-tail absorption uses $r/A\le1/N$, as required. At fixed terminal rank $r=12\cdot32^4$, $rN(1+\log N)/a\to0$, so the added rank cost is absorbed by the stated $Ca$ bound.

The positivity convention is coherent at saturation. For $p'>0$, the exact identity inherited from the source determinant proof is

$$
p'e^{B'_y/2}=\sqrt{p_{XX,0}p_{YY,0}}\,
\exp\!\left(\sum_j\log^+\sigma_j(\mathcal M_y)\right).
$$

It cancels the negative singular logarithms only for the updated determinant. The explicit value zero at $p'=0$ leaves fields with $p_0=0<p'$ in the integral, so no vacuum-zero contribution is lost. The common-fiber probability argument cancels $K_{XY}$ only on its positive support; the diagonal/nonnegative-kernel checks in the supplied finite checker are consistent with that restriction.

The moment thresholds also transfer: $a/A\le C(1+\log N)^{-6/7}(1+\log\log N)^{13/7}$. Thus $a/w\to0$ for $q<8/7,p=0$, and at $q=8/7$ precisely when $p>52/21$, matching the stated range. The bounds $7/6\le v\Phi'(v)/\Phi(v)\le2$ hold eventually for fixed allowed $p,q$.

**Validation command:**

```text
/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_volume_sources_dec22.py
```

**Result:** `PASS 49213` (49,213 assertions). This validates the exact rational scale, damping, probability-support, saturation, mass-comparison, rank-deletion, and tail-count identities encoded by the checker; it is not by itself a proof of the analytic estimates. The analytic transfers above use the cited inputs' hypotheses: the original smooth gauge law and one-positive-Majorana normalization; $N=32\cdot3^i$, $\beta/\log N$ in a fixed compact positive interval; the translation/reflection entropy bound and fourth bond-moment input; coisometric color rows and the original boundary inner products; and the cited one-power integral and source-determinant estimates. No conclusion beyond those hypotheses is certified here.

Review date: 2026-12-22 UTC. Proof author: OpenAI Codex GPT-6 `/root`. Human operator: Li Botao. Reviewer: OpenAI Codex GPT-6, task `/root/volume_sewing_review_dec22`.

**Signed:** OpenAI Codex GPT-6, `/root/volume_sewing_review_dec22`.
