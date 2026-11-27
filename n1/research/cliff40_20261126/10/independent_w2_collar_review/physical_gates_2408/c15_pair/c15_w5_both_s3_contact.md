# C15: exact two-continuous-center transfer and genuine exterior sign reversal

Pins: original October 3456e5e75cf8d4cd558955a5c7638fba2d68f464
YM/RG/Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad 32–51,53–79;
History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f 120–128.
Same two fixed terminal angle marks, N6→2 m=0 AP actual bare first
positive lift, complete tag laws, and z=log2 diagnostic as
c15_w5_s3_center_sign_joint.md SHA
7f7897879fdf72e7576816aaed201fb62de579974dc06094811455dc39453f20.
Both centers a=0,b=(1,0,0,0) are now integrated over actual SU(2).
No term replaces their exterior fixed terminals by Haar.

By native covariance, integrate both fine gauge site variables h,k
at the embedded centers (stars disjoint). The fine action, original
lifted Pf (conjugation and unchanged AP seam), full native tag priors,
and any gauge-invariant χχ mark stay unchanged. For each fixed
original fine field and complete label, retain exterior common
factors. The incident noise exponent is
   P·h+B·k+h^T M k,
where P,B collect the six external labels per center and M is
the actual real 4x4 bilinear sum of the two shared oriented
labels. Nothing assumes that these two contributions are equal
in general. Fubini over the two fine Haar gauges, keeping whole
raw weights, gives the exact transfer
  F = ∫_S³ exp(B·k) Z(||P+M k||) dk,
  Z(r)=Σ_{n≥0}(r²/4)^n/[n!(n+1)!].
If P_λ is the only λ change and B_τ the only τ change (the
actual distinct external marks), put W=P+Mk and U=Z'(||W||)/||W||.
Then exact raw jet integrands, all with the same exp(B·k), are
  F: Z,  F_λ: U(W·P_λ),  F_τ: Z(B_τ·k),
  F_λτ: U(W·P_λ)(B_τ·k).
The connected contact is (F F_λτ−F_λ F_τ)/F². If using other
marks that move M, differentiate W itself and keep the actual
ordered contact and radial Hessian. Original gauge-invariant h
multiplies all raw jets before outer integration; pointwise log
contact must not be substituted for a normalized χχ response.

**Actual residual exterior control.** In native N6→2 with both fine
centers integrated, start with fine U=I, external outgoing spatial
marked links exactly V=T=iσ1 and V=I elsewhere. Both parallel
shared labels contribute z I, hence M=2z I. In quaternion
coordinates e0=I,e1=T each center has one outgoing marked edge
and five other external labels. Initially
   P=B=z(5e0+e1), P_λ=B_τ=−z e0.
For a distinct true exterior, flip only the fine gauge sign at
the embedded exterior coarse site a+e1 (not a nor b). This keeps
the entire fine field pure gauge and all original Pf/labels
unchanged. The marked a→a+e1 and its distinct periodic reverse
positive label both flip fundamental sign in the predictor.
The former changes the e1 field and the latter one e0 field;
the four other a external labels are untouched. No b-incident
output terminal or M changes. Exactly
  P=z(3e0−e1), B=z(5e0+e1), P_λ=+z e0, B_τ=−z e0.
The flip is outside the integrated centers and is not a
symmetry changing fixed V in the residual ensemble. A and B
fields below are computed separately for genuine oriented
labels, not treating neighbor pairs as a single label.

In these two actual cases the connected contact divided by z²
equals respectively +Cov(h0,k0) and −Cov(h0,k0) in their
correct joint tilted Haar laws. The exact replay encloses the
two positive covariances as
  first: (0.00861330722,0.00861330729);
  second: (0.01388360637,0.01388360650).
Thus a strictly positive vs negative contact persists after
integrating both continuous centers. The two underlying fields
have the same complete adjoint h at flatness, so this proves
a residual contact sign change only; no ambient normalized
χχ sign. Strict flat branches and finite continuous fiber
moments give persistence on nonempty true open exteriors
(and after small noncentral perturbation).

**Exact deterministic quadrature.** On this exterior pair
W lies in the span of fixed P and k, and ||W||²/z² =
||P/z||²+4+4(P/z)·k; B is planar. The joint raw moment
requires only the first two coordinates X,Y of S³, with
moments zero for an odd power and
 E[X^(2i)Y^(2j)]=(2i)!(2j)!/[4^(i+j)i!j!(i+j+1)!].
Use the degree-29 exp polynomial, the radial degree-16
polynomial in ||W||², and its differentiated polynomial.
All monomial integrals are rational, not grid estimates.
The replay's exact tails use |B·k|<21/5, ||W||²/4<9,
the geometric ratios for the first omitted exp/Z/U
coefficients, and (21/5)<7 log2, 6<9 log2 for cofactor bounds.
The rational log2 surrogate differs by <10^-15, which changes
each exact raw integral by at most 14·2^14·10^-15 (the entire
two-site interaction norm in units of z is <14 and normalized
test marks h0,k0 have magnitude ≤1). A common absolute raw
error <2.461e−10 suffices, with rational product/quotient
propagation; verifier fails closed on the sign intervals.
CPU only, no sampling, GPU or Git.

The next actual multi-site input is again the full exterior
and pair matrices for each residual original label. A third
center not adjacent to either may factor conditional on the
remainder; a third sharing a coarse edge generally needs its
own residual matrix, never a recycled planar covariance.

