# C15 ambient bridge: original outside sectors have both signs; exact complement invoice

Original pinned October Block.lean/History.lean, N6→2 first AP lift,
fixed V, full native labels, and angle conventions as in the
staged c15_w5_full_normalized_chichi_tubes.md SHA256
52e9c78098c6873ca10470ce81e3fc0a8b209e80d72751f90e2f476f860db78e.
No change to the two marks or their original body.

**Actual exterior control.** Use flat pure-gauge fine fields obtained
from identity by coarse-center fine gauges only at a=0 and b=(1,0,0,0)
(coarse labels), with other gauges I. Write T=i sigma_1 and
g=(3+4T)/5. Choose (g_a,g_b)=(g,g) or (g,g^-1). Wilson action,
oriented first-lift Pf, adjoint trace h, and all original complete
tag priors are unchanged. Native predictor is the tagged-covariant
exact flat connector g_x g_y^-1 at every supported tag. All output
V are kept exactly as in the original paired test (two marked outgoing
spatial edges V=T, all other V=I). Thus the two shared axial positive
labels contribute J=2z in the first field and J=−14z/25 in the second:
ReTr(g g)=−7/25 times 2 in the latter. The derivative slopes on the two
external angle marks both equal −3z/5 at either field since
ReTr(T² g_a^-1)/2=−ReTr(g_a^-1)/2. Hence the original sign-integrated
mixed contact has strictly positive sign at the first field and
strictly negative sign at the second. The denominator of
  L=A'B' tanh(J)(1−tanh² A)(1−tanh² B)
       /[1+tanh J tanh A tanh B]^2
is strictly positive and neither field has saturated finite A or B.
This does not make the two fields gauge-inequivalent at the fine
level; rather they are distinct under the *two-center sign* quotient,
and the original V is fixed, so they are genuine different histories
in precisely this fixed-output body. Both give strictly positive
body density, and strict original flat branches let the signs persist
on nonempty open fine Haar neighborhoods for all supported tags
(with the original positive Pf locally). The small H± of the
paired proof can be chosen disjoint from these two neighborhoods.
The negative example also persists after a sufficiently small
noncentral defect. There is no ambient contribution sign theorem
from this control. In particular it tests local contact, not the
full mixture cumulant or an alleged singular sign under full SU2
orbit integration.

**Useful uniform physical mark envelope.** At original m=0 on any
fine field let T_f=D_W+Q^TQ, M=Q T_f^-1 Q^T. The original gap
ensures the inverse. For accretive D_W, T_f+T_f^* >= 2Q^TQ.
Congruence by T_f^-1 Q^T yields
  M+M^* >= 2 M^* M, hence ||I−2M||<=1.
It follows 0<=Re(I−M)<=I. For charge-normalized original h,
the real spin/color trace of one site block of 3(I−M), this gives
0<=h<=36, uniformly in the fine field. This is substantially
sharper than a bare inverse norm/lift-gap estimate; no h margin
inside every local collar is assumed. It requires the original
positive m=0 real part, not automatically a negative tuned mass.

**Exact ambient complement invoice.** Use a fixed tube event H,
w=mu(H) full probability, K=H^c. Write h_H, h_K for conditional
means; R_H, R_K for their complete normalized mixed angle responses
(contact plus cumulant); bars for group means. Derivatives of w at
the nominal angles are
  w_lambda = w(1−w) (Sbar_H−Sbar_K),
  w_tau = w(1−w) (Tbar_H−Tbar_K),
  w_lambda,tau = w(1−w)[ Delta( E L + Cov(S,T) )
                  +(1−2w) Delta(E S) Delta(E T)].
Use precisely the angle-dependent weights of the original conditional
laws and keep H fixed during differentiation. Direct differentiation
of hbar=w h_H+(1−w)h_K then gives the equality
  R_total = w R_H+(1−w)R_K
       +w_lambda (Cov_H(h,T)−Cov_K(h,T))
       +w_tau (Cov_H(h,S)−Cov_K(h,S))
       +w_lambda,tau (h_H−h_K).
This reduces the remaining same-law acquisition to a single
signed upper enclosure of the last four displayed terms. Compare
it to a strictly positive lower bound on w*(-R_H); conditioning
alone supplies neither w nor the other terms.

The universal envelopes |S|,|T|<=z and |L|<=z² and 0<=h<=36
show |R_K|<=54z²: |Cov(h,L)|<=18z² by Grüss and
|Cum(h,S,T)|<=36z² by Cauchy on the two centered scores with
|h−Eh|<=36. The two first-derivative cross terms are each at
most 72w(1−w)z², and the weight mixed term at most
288w(1−w)z². These bounds do not dominate the earlier actual
tube margin, which in addition has unknown w tending to zero
under unrestricted shrinking. Thus no absolute-complement budget
or ambient sign follows from current exact stage pins; a new
same-law integral/mixing/symmetry bound must replace them.
In particular a one-sided pointwise sign of L on the complement
cannot be used: the explicit actual controls above refute it.
Do not infer failure of W5 norm bounds or actual mixing from
this obligatory sign accounting; the norm permits cancellations.
No sampling/Git.

