# C15: exact two-center sign orbit and its nonzero fixed-terminal mixed contact

Source: October 3456e5e75cf8d4cd558955a5c7638fba2d68f464
YM/RG/Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad
32–51, 53–79 and History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f
120–128. Predecessor c15_w5_disjoint_star_center_gate.md SHA256
ce87025cb5c21c9b4680b385449da8db4b44dd36b13de3794cdfdc397b4de998.
All output edges remain fixed; only a subgroup of the fine Haar gauge
orbit is integrated. Use the original first body whenever positive
normalization is needed; no extension to an effective body without
verified orbit invariance and no Calendar claim.

Choose two coarse centers a,b whose fine-link stars are disjoint.
Coarse signs s,t in {±1} arise by the periodic fine gauge I or -I at
each center. This subgroup preserves fine Haar, the original adjoint
Pf and its marked mass/source observables unchanged by the two signs,
Wilson action, and all original tag weights (tag by tag). For fixed
fine U and a full native tag, let r_e=ReTr(V_e Q_e^-1)/2. The noise
orbit's sign-dependent exponent is exactly A s+B t+J st, where
 A=sum over edges incident only to a of z_e r_e,
 B=sum over edges incident only to b of z_e r_e,
 J=sum over ALL shared positive output labels of z_e r_e.
Base noise terms independent of the signs, including every penalty
normalizer, are kept outside. With original common z, put z_e=z.
No sign is inserted based on edge orientation: -I is central so
each end contributes its sign in either direction.

The exact orbit average (not the unnormalized sum) is
 Z(A,B,J)=cosh A cosh B cosh J+sinh A sinh B sinh J.
Fine Haar invariance and Fubini replace the original integral by
the same fine integral with this averaged likelihood. This does
not assert that the original conditional distribution is uniform
on the orbit. In particular: an observable even *under each sign*
can be moved outside the sign sum but the original outer weight Z
must remain. A mark only even under the simultaneous sign flip can
contain st; its exact multiplier is
 E[st | orbit]=(j+ab)/(1+jab), a=tanh A, b=tanh B, j=tanh J.
Thus mere simultaneous evenness does not remove the relative sign.

Mark two distinct EXTERNAL coarse edges, one incident only to a
and one only to b, varying V_e by actual left SU(2) group angles
lambda and tau. Then A=A(lambda), B=B(tau), J stays fixed, and
the exact shared-sign mixed jet on the averaged weight is
 partial_lambda partial_tau log Z = A' B' C,
 C = j(1-a^2)(1-b^2)/(1+jab)^2.
This is the two-spin covariance, not product of marginal means.
There is no bare mixed angle contact on these distinct edges.
The new mixed log contact comes from exact orbit averaging. It
vanishes if J=0, but generically not otherwise. Haar-integrating
all shared output labels would force J=0 only by changing which
output law is being studied; it is not permitted for fixed V.

For a sign-even angle-independent mark F, at actual full normalized
orbit law mu proportional to the averaged same kernel, the normalized
mixed derivative is
 partial_lambda partial_tau E_mu F
   = Cov_mu(F, A'B'C)
     + Cum_mu(F, A' E[s|orbit], B' E[t|orbit]).
If F depends on these angles, add the two first-derivative covariance
terms and E_mu F_{lambda,tau}; if the two angles touch the same edge,
retain the original ordered contact as well. Therefore the exact
finite orbit computation supplies the missing conditional mark, not a
proof of nonzero full normalized response: on a single orbit F fixed,
both outer terms are zero. No inference about uniform W5 tail payment.

**Native angular control.** In the true finite N6→2 L3 geometry take
a=0, b=(1,0,0,0) in coarse coordinates. At U=I every supported label
has Q_e=I. Use V=T=i sigma_1 on one external spatial edge at each
center, and V=I on every other original coarse label. The shared
labels are both axial positives, including the periodic reverse
displacement. There are six external labels per center, so
 A=B=5z, J=2z at the angle origin. Actual left variation by T
on the two chosen V gives r'=ReTr(T^2)/2=-1, hence A'=B'=-z.
For z=log 2, the exact rational conditional residual is
 C=835584/219956435405>0,
 so the averaged likelihood's mixed log-angle response is C z^2.
The matched j=0 negative control yields exactly zero. Changing
which legitimate external edge is varied does not change this flat
calculation. This is an original finite fixed-V local angle check,
not a whole-law sign sample; z=log 2 is a diagnostic parameter,
not a claim about any admitted physical history.

