# Independent AI review of the analytic good-weight damping lemma

**24 November 2026. Human operator: Li Botao (`lbotao399-stack`).
Reviewer: ChatGPT, GPT-6 Astra Pro, construction-audit subagent.**

Issue 46; continuing Issue 27. This reviewer did not author
[analytic_good_damping.md](../labels/analytic_good_damping.md).
The review covers that final proof and its stated use of
[the inherited soft-partition theorem](../../stage40_locality_20261124/background/analytic_soft_partition.md),
at scientific input `4afe352b91ec4deee2944fc347680fc0d9c4bc6d`.
This is a separate AI proof review, not a human referee report or a
formal proof-assistant certificate.

## Checked calculations

For `x>=1`, the phase bound is
`k |arg z|<=k/(4k-1)<=1/3`. The modulus and cosine estimates give
`Re(z^k)>=(3/4)(17/18)x^k=17x^k/24>=x^k/2`.
Both inequalities are valid at `k=1`, including the boundary of the
stated complex disc.

For `0<=x<=1`, the series estimate
`|z|^k<=exp(1/4)<=4/3` gives `Re(z^k)>=-4/3`.
Since `x^k/2-2<=-3/2<-4/3`, this proves the other case. Thus the
claimed `exp(2t) exp(-t x^k/2)` estimate holds for every real `t>=0`.
The analytic power is an exponential of an entire function; its use
does not require a choice of a complex logarithm of the good weight.

The outer radius in the proof is exactly the inherited one:

\[
 \frac{216(e^{3\rho/2}-1)}{g^2r^2}
 =\frac{216}{g^2r^2}\frac{g^2}{432t_0}
 =\frac1{2t_0r^2}\le\frac1{4k},
 \qquad 2k\le t_0r^2.
\]

The twelve-variable Cauchy sum at `sigma=rho/2` is exactly
`(1-1/2)^(-12)=2^12`. The modulus bound at the fixed real center is
uniform on that outer polydisc, so its real damping factor remains
outside the complete coefficient sum. The canonical Taylor
factorials are already incorporated in the coefficient convention.

## Verdict and scope

**Accepted as stated.** Equation (13) proves a complete local coarse
coefficient bound with half the original real good-weight damping.
Its proof preserves the inherited weights, radii, compact fine fields,
and physical normalization. No hard-good implication is used.

The limitation in section 4 is necessary: this estimate holds at fixed
real fine fields and a fixed real coarse center. It does not bound
coarse derivatives of a changing normalized gauge measure. Nor does it
justify independent contraction of separated collars. The instruction
to sum unrestricted exterior labels exactly before taking coefficient
norms avoids an unintended exterior-volume charge. No C12/C13 score or
continuum milestone follows from this local lemma alone.
