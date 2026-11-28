# Literal short normalized N18 AP receiver: one-sided majority logic and a same-normalizer falsifier

Use original full positive compact N18 thermal AP transfer T, original complete oriented lower-spin magnetic O, and SAME Z=Tr T^18. Genuine separated t=4,5,6 all satisfy conservative source-strip geometry. Write r=min λ_i/λ_j and t6-positive weights normalized to a probability ν6. Source-normalized U_t uses the literal symmetric weights |O_ij|²(λ_i^t λ_j^(18-t)+λ_i^(18-t)λ_j^t)/(2Z). This receiver is algebraic on true native traces, not an acquisition or a proof of majority.

## What two traces can and cannot certify

Under ν6, U4/U6=E[cosh(5g)/cosh(3g)], g=-log r, and the response at r0=.99 is 1+κ4, κ4=.0008079380232061425. Thus (U4/U6−1)/κ4 bounds the outside fraction FROM ABOVE, as in BAND.md; it cannot be inverted to bound it from below. A long-tail pair may have large contrast but small U6 weight.

If the actual composed contact U0=1/2 Tr ρ{O,O*} is available (this is not coincident raw Grassmann), its known upper 16 supplies a weak lower, not an identifiability guarantee: by scalar log convexity in lag and Hölder across the selected outside pairs, U4_out≤U0_out^(1/3) U6_out^(2/3)≤U0^(1/3) U6_out^(2/3). Then
   f_out ≥ [(U4/U6−1−κ4)_+]^(3/2) sqrt(U6/U0).
Use matched actual U0 or conservative upper, and directed intervals around the positive differences. It is incorrect to claim arbitrarily small outside mass for fixed U6 and bounded O for all contrasts, but even explicit U0 can fail to identify which side of half is real.

Exact falsifier in check.py: one finite positive AP transfer with the SAME trace Z, four even λ=1 and four odd λ=(.98,.1,1,.5), and sources that only flip the paired parity in one direction and have norm <1. Set common normalized U0=1/1024, and use two positive contact mixtures: A on ratios {.98,.1} versus B on {1,.5}. Solve exact intersection of their two line segments in (U6/U0,U4/U0). Choosing squared source coefficients 2 Z U0 w/(1+r^18) realizes the trace weights exactly in this SAME positive T. Both match U0≈.0009765625, U4≈.00091661119, U6≈.00091362515, but outside U6 fraction is 1 in A and .001110808647 in B. No all-model determination of half-band from just these two traces (even knowing exact contact, Z and source uniform norm). This is a finite mathematics falsifier of an inference about the true receiver, not a synthetic assertion about what original marginal law does.

## A genuinely usable three-trace sufficient condition

Let X=cosh(4g)/cosh(3g)−1, Y=cosh(5g)/cosh(3g)−1 under ν6, μ=E X=U5/U6−1, ν=E Y=U4/U6−1. Native t5 is separated and no condition on half-link residue. On the near band X≤κ5, κ5=.0003534461102843700. Convexity of log cosh gives cosh(4g)^2≤cosh(3g)cosh(5g), so X²+2X≤Y. Let W=(X−κ5)_+. Then E W≥(μ−κ5)_+ and E W²≤ν−2(1+κ5)μ+κ5². Cauchy–Schwarz gives
   f_out ≥ (μ−κ5)^2/[ν−2(1+κ5)μ+κ5²]   if μ>κ5.
In particular outside fraction is strictly >1/2 whenever μ>κ5 and ν < 2μ+μ²+(μ−κ5)^2. A verified lower μ, upper ν suffice for this strict test because its RHS increases there; reject inconsistent same-law intervals (mathematical ν≥2μ+μ²). This lower is often not sharp but does certify majority on an actual known finite kinetic control (r≈.450469, bound .98258) with no native ambient implication. The counterexample above gives different t5 on the two sides, but neither simple three-trace bound is optimal for that example. Never pool independently normalized energies or omit twists.

No presently verified full native N18 AP numerical U4/U5/U6 intervals, so NONE of these tests resolves actual majority. The missing authoritative receipt is three true common-law separated return traces or a certified contact normalization and much stronger t4/t6 contrast. No sampling/GPU/Git. Replay python -W error -B check.py.
