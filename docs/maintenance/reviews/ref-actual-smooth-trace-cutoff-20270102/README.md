# Explicit globally smooth trace representative for the actual fixed positive-type convolution cutoff

This is the concrete cutoff choice feeding the new physical scalar-only
startup. It obeys the literal Paper.Target.IsCutoff trace regularity on
all of R, not merely smoothness on SU2. It retains the same fixed
cutoff throughout the eventual new solved family and is not the
previous sharp cap or a non-positive-type plateau. Mathematical
source proof, not a native formalization of SU2 character expansion.

## 1. Exact fixed seed and support

For the actual SU2 fundamental operator norm,
s(g)=||g-1||²=2-Re Tr(g). Let delta>0 (one FIXED real number) obey
2 delta < min(1/1000, epsilon_index, actual absolute physical Roof
margin adjusted for its representation norm convention).
Choose the precise seed

    f_delta(g)= expNegInvGlue(delta²-s(g)),
    expNegInvGlue(v)=exp(-1/v) for v>0 and zero otherwise.

This is the exact seed of the pending strict target support
leaf ActualTargetConvolutionSupportJan02.lean. The earlier
alternative bump exp(-1/(1-s/delta²)) has the same support
and analogous proof, but is not literally the same numerical
cutoff. We now choose this exact displayed seed once, BEFORE
the new physical scalar preparation/fitting; no cutoff
replacement within an already fitted history.

This seed is nonnegative, continuous, smooth as function of
Re Tr(g), central and inversion-even. It is positive at the
identity. Use the actual normalized Haar measure on SU2.
Define

    c_delta(g)=int f_delta(v) f_delta(g^-1 v) dHaar(v).

It is nonnegative, central, inversion-even and positive-type:
the finite matrix c_delta(g_i^-1 g_j) is the Gram matrix of
the corresponding left translates of the real seed in L²(Haar),
by Haar translation. Its identity value is int f_delta²>0,
since it is positive on an open neighborhood of identity
with positive Haar measure. Cauchy--Schwarz gives c_delta(g)<=c_delta(1).
If c_delta(g) !=0, a nonzero integrand is possible and gives
||v-1||<delta and ||g^-1 v-1||<delta. The exact unitary
chord triangle and inversion invariance give
||g-1|| <= ||v-1||+||(g^-1 v)^-1-1|| < 2 delta.
Hence the one support choice guarantees the true desired
physical top roof and target index thresholds on nonzero
weight for all sides and bare beta. It does not force every
intermediate generated stage to have raw fields within the
microscopic cutoff.

## 2. Actual global smooth trace representation

Set t=(Re Tr(g))/2 in [-1,1]. Write F(t)=expNegInvGlue(delta²-2+2t).
For theta in [0,pi], t=cos(theta), and SU2 Haar integration of
a class function uses (2/pi) sin²(theta) dtheta. The real irreducible
characters are chi_n(theta)=sin((n+1)theta)/sin(theta)=U_n(t),
n>=0, where U_n is the Chebyshev polynomial of the second kind.
The two limiting values at theta=0,pi are the polynomial values,
so there is no singularity.

Define the actual coefficients

    a_n=(2/pi) int_0^pi F(cos(theta)) sin(theta)
                                      sin((n+1)theta) dtheta.

The function F(cos(theta)) sin(theta) is smooth, odd and
2pi-periodic on the full real line. Repeated integration
by parts on the full period thus gives, for EVERY integer q>=0,
a constant C_(q,delta) with |a_n|<=C_(q,delta)(n+1)^(-q).
This is a rapid coefficient bound at fixed delta, not a
uniform small-delta claim. The characters are orthonormal in
the central Haar L² space by the elementary sine orthogonality.
The Fourier sine expansion and the rapid convergence give
f_delta(g)=sum a_n U_n(t), with endpoints by continuity
and the uniform |U_n(t)|<=n+1 bound. Central convolution acts
by the usual Schur character orthogonality:
chi_n*chi_m=0 if n!=m, and chi_n*chi_n=chi_n/(n+1).
For clarity this follows by writing each character as the sum
of diagonal matrix coefficients of the n-th symmetric power
of the defining SU2 representation, integrating the product
against the adjoint coefficient of the other factor, and
using the normalized Haar orthogonality factor 1/(n+1).
The real seed is inversion-even, so the convolution here is
exactly the correlation chosen above. Absolute uniform
summability justifies termwise convolution. Consequently

    c_delta(g) = sum_(n>=0) [a_n²/(n+1)] U_n(t),        (1)
    c_delta(1)=sum_(n>=0) a_n².

The explicit smooth extension outside the trace interval
can be made without assuming a general extension theorem.
Choose one ordinary smooth real cutoff b with b(v)=1 for v<=0,
b(v)=0 for v>=1 (construct from the same flat expNegInvGlue).
Put d_n=(n+1)^(-2) and

    B_n(t) = b((t-1)/d_n) b((-1-t)/d_n),
    P_n(t) = B_n(t) U_n(t).

B_n is 1 on [-1,1], vanishes outside [-1-d_n,1+d_n],
and each fixed derivative of order k has uniform bound
C_k(n+1)^(2k). On that slightly enlarged interval the
polynomial still satisfies ||U_n||∞<=C(n+1): for t>=1
write t=cosh(u), u>=0; t<=1+d_n gives
u<=sqrt(2d_n), and

   U_n(cosh u)=sinh((n+1)u)/sinh(u)
       <= (n+1) cosh((n+1)u) <= (n+1) cosh(sqrt(2)).

The negative endpoint follows from U_n(-t)=(-1)^n U_n(t).
Inside the interval [-1,1] the sine bound gives n+1.
The elementary Markov polynomial derivative inequality on
the enlarged interval, after scaling to [-1,1], now bounds
each fixed derivative of U_n there by C_k (n+1)^(2k+1)
(repeat the first derivative estimate; derivatives beyond
degree n vanish). Leibniz and the B_n derivative bound give
the same form for every fixed derivative of P_n on ALL real
t; outside the compact enlarged interval it is zero.

Therefore for every k the series of k-th derivatives of

    K(t) = sum_(n>=0) [a_n²/(n+1)] P_n(t)

converges absolutely and uniformly on R, by choosing q in
the rapid a_n bound larger than k+1. Termwise differentiation
proves K is globally C^infinity, not merely a one-sided
smooth function at t=±1. Since P_n=U_n on [-1,1],
kfun(r):=K(r/2) is a literal globally smooth trace
representative with c_delta(g)=kfun(Re Tr(g)).
Together with the preceding positivity and support this
proves exactly the analytic IsCutoff fields.

## 3. Actual scalar startup shift, positive and fixed

Let c1=K(1)>0. Near the identity use s=2-Re Tr(g) and
the physical normalized local factor c_delta(g)/c1.
Since t=1-s/2, the log slope in the previous physical
scalar extraction is exactly

    kappa = -(d/ds) log(K(1-s/2)/c1) at s=0
          = K'(1)/(2 c1)
          = [sum_n a_n² n(n+2)] / [6 sum_n a_n²].             (2)

Here U_n'(1)=n(n+1)(n+2)/3, obtained either from its
recurrence or by taking the theta² coefficient in its
sine formula. Derivative summation is justified by the
same rapid uniform bounds. Thus kappa is finite and
nonnegative; in fact positive since the fixed compactly
supported nonconstant seed cannot have only a_0 nonzero.
Consequently the actual normalized physical factor is
exp(-beta s/2) c_delta/c1 and its extracted linear log
coefficient is -(beta+2 kappa)s/2. The higher remainder
is smooth O(s²) on one fixed positive collar around s=0.
This is the exact kappa and zeta=beta+2kappa used by
the new physical scalar-only startup for this precise
convolution, not an independently chosen coupling correction.
All constants may depend on delta, which is fixed at the
start; the asymptotic preparation delay must absorb these
actual constants. The cutoff is not a plateau and it
is not a positive-type approximation to a plateau with
identical coefficients.

No claim of strict Lean compilation of this smooth
trace-series argument, nor of the entire newly fitted history.
The strict physical support leaf is a separate proof of the
actual nonzero-weight chord implication with this same seed.
