# FU01: a finite strict enclosure, with no signed endpoint assertion

Author: OpenAI ChatGPT, GPT-6 Astra Pro, coordinating root, under Guo
Shaoyang. This is an enclosure of the original exterior-integrated
anchor. No gauge integral is evaluated numerically and the old sewing
error is unchanged.

## Original full source bound

Use the complete E+B probe and common-reference construction at the
locked #261 head 426a847ae2adc11a07d7c83394b946b4ebd47243. Denote
the integrated centered electric and magnetic source readouts by e_i
and b_i as in boundary_channel_cancellation.md. The latter b_i is not
the Ward-defect notation used in the old original_condition input.

The full six-plane Clifford calculation in #261 separates into two
orthogonal three-plane sums. Each undifferentiated electric or magnetic
row has squared Frobenius norm at most 48 per site; each centered
derivative has squared norm at most 24 N^3. The full original probe
still has squared norm at most 96. With both original unitary readouts,

|e_i|, |b_i| <= 48 N^(3/2) kappa,
|e_i-e_i*|, |b_i-b_i*| <= 48 N^(3/2) e_N.

These are full original-measure bounds. The component split is used
only to expand the unchanged source; the full probe and every mixed
term remain. All references and the actual exterior marginal are shared
between summands. Real parts are taken after complete contraction.

The exact electric-self cancellation gives
p*=b_1* e_2* - b_2* e_1*. Hence, defining a positive deterministic scale

Lambda_N = 4608 N^3 kappa^2,
r_N=e_N/kappa,

the original signed anchor obeys

|p*|/Lambda_N <= (1+r_N)^2.                               (1)

The original c-source bound 96 N^(3/2) and T-source bound
48 N^(3/2) give, with delta*=c_1* tau_2*-c_2* tau_1*,

|delta*|/Lambda_N <= 2(1+r_N)^2.                           (2)

Lambda_N is merely an explicitly defined common scale. It is not
the physical c2^2 and supplies no current or determinant lower bound.

## Finite interval certificate

Keep exactly the old positive mass and error:

m=1/2592, beta=4 log N, t=N/3,
kappa=2592(2592/2593)^(N/3-4),
e_N=20737^2[64+1444 pi^2 N^6] kappa^3,
E_P=4608 sqrt(2) N^3(2 kappa e_N+e_N^2),
E_D=9216 N^3(2 kappa e_N+e_N^2).

The already proved #261 envelope is r_N<r0=10^(-12) for every
3|N, N>=600006. It is rechecked without improvement by exact rational
arithmetic. Therefore the following strict intervals retain the entire
original integral:

p*/Lambda_N in (-(1+r0)^2, (1+r0)^2),
delta*/Lambda_N in (-2(1+r0)^2, 2(1+r0)^2).                (3)

The SAME old errors, divided by the SAME positive scale, satisfy

E_P/Lambda_N < (3/2)(2r0+r0^2),
E_D/Lambda_N < 2(2r0+r0^2),                               (4)

where sqrt(2)<3/2 is used only to print rational endpoints.
Neither (3) nor (4) is a newly improved sewing estimate.

The executable certificate prints the exact rational endpoints of
(3)--(4). Both signed intervals contain zero. This is a rigorous finite
outer enclosure with a specified N window; it is explicitly NOT a sign
certificate or a numerical estimate of the anchor. The small error
cannot choose a sign inside this interval.

## Minimum missing input and the conditional positive alternative

For the unchanged #261 anchor test, a certified interval [L,U] for the
actual p*/Lambda_N must satisfy L>E_P/Lambda_N for a positive endpoint,
or U<-E_P/Lambda_N for a negative endpoint. Delta needs its own
same-witness interval excluding its error. The particular positive
polarization conditions in signed_projected_channel.md are sufficient
suppliers, not new necessary B08 criteria. That note retains the mixed
Gram terms and gives quantitative p and delta margins when supplied.

For a future finite certificate using that sufficient supplier, put
Q_N=a_+a_-/Lambda_N, s=5185/(2*2592*2593), and let U_P,U_D
be the rational upper endpoints in (4). A sufficient uniform comparison using (4) is

Q_N > 2 U_P / [(91/200)s^2],
Q_N > 2 U_D / [(13/30)s].

The program prints these rational thresholds as well. It does not provide
a physical lower bound for Q_N, the polarization inequalities, or a finite
frequency-defect bound. Thus their numerical arithmetic is a conditional
comparison, not an observed endpoint margin. The first threshold is the
larger one; all comparisons use the same original normalization.

The finite window in (3) concerns only the outer enclosure. It is not a
finite onset for the inherited frequency theorem, for positivity of the
two cancelling EE channels, or for the unproved polarization condition.
The companion program checks rational arithmetic and the stated
analytic-bound conversion; it performs zero original Haar integrals.
