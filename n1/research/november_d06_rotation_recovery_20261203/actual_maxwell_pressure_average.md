# Exact parameter-averaged microscopic action susceptibility

R94 D06 Issue #300 / PR #303, operator Renko6626, native Dot root.
Input 54affc94e0b621373a2495bf75c22a664a1f3655.
Use the actual local Maxwell law in far_candidate.md (frozen blob
690f98573a880ecdf6849b63c49adbe3049f7804). Keep precisely the compact
admissible interior (lambda,u) rectangle and compatible volume
calendar of R92 actual_action_pressure_channel.md, blob
a78db3930d00255b0919f27177d4a6ac2633613a, §2, equations (3)-(6):
ell=log N, beta=lambda ell, m=-u/ell, fixed u for each beta derivative,
strict compact margin for every b=lambda u. The R92 compact-uniform
native good-set, log V/beta ratio and tiling constants are required.
No analysis at a prescribed arbitrary regulator outside that rectangle.

Let p_N=log Z/V be the original signed oriented pressure, Z>0.
Native all-AP and exact finite differentiation of the ORIGINAL
uncompressed partition give p_beta=-omega e_s,
p_betabeta=hat C_omega,ss(0). By local Maxwell and uniform fixed-test
constants over the rectangle,
```
   beta omega e_s -> 9/2
```
uniformly: otherwise a sequence of parameters violating the statement
would have a tight diagonal subsequence of the same rooted fields,
with the same limiting Ward/strip estimates, and thus the same
Maxwell limit and moment convergence. R78 restoration is compact-uniform.
Define f_N(lambda,u)=-ell p_beta(lambda ell,-u/ell). Then uniformly
f_N -> 9/(2 lambda) and at every fixed u and N
```
 -partial_lambda f_N = ell² p_betabeta.
```
For any fixed interval [lambda1,lambda2] in that rectangle
integration by parts, with no differentiation of any positive
compression cutoff, gives
```
 int_(lambda1)^(lambda2) beta² hat C_omega,ss(0) d lambda
   = -[lambda² f_N]_(lambda1)^(lambda2)
     + int_(lambda1)^(lambda2) 2 lambda f_N d lambda
   -> (9/2)(lambda2-lambda1).
```
Uniformly in u. R92 (2)-(4) bounds the positive compressed Fourier
supremum of e_s between its zero mode and the signed zero mode plus
sp, the two zero modes also differing by sp. Thus the SAME limit
holds with beta² max_k hat C_mu,ss(k) as integrand, i.e. the
previous bounded average is now asymptotically sharp.

Independently the fixed-offset limiting kernel in far_candidate.md
has total sum 9/2. Indeed the per-type stencil weights of e_s sum
to one; its limiting covariance is a finite stencil sum of
(3/2) P_sigma,tau(h)^2. The latter kernel is nonnegative and
absolutely summable by the d^-8 bound. Parseval and projection
idempotence give sum_(h,sigma,tau) P_sigma,tau(h)^2 =
int tr P(k) dk/(2pi)^4 = 3, hence the total 9/2.
This matching of a parameter-averaged actual zero-mode with the sum
of the limiting fixed-offset kernel is NOT an interchange of the
cutoff limit with the unaveraged lattice sum, not absolute covariance
tail control, and not any bound at a prescribed stiffness/mass or
at physical separated distance. The complete q source still needs
a new argument; no score, G or D06 acceptance change.
