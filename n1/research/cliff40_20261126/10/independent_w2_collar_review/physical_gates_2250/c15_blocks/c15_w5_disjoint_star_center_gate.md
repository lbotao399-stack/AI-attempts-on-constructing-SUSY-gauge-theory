# C15: two disjoint fine-link stars with one common coarse score

Pins: original October repository at 3456e5e75cf8d4cd558955a5c7638fba2d68f464,
YM/RG/Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad 32–51, 68–79,
and YM/RG/History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f
120–128 (joint fine/coarse gauge covariance). The centered first
adjoint lift is the same bare finite lift used in #173 and the original
c15_native_center_seam_body_ratio.md. This note tests the actual kernel
and positively oriented first body, not Calendar or an admitted path.

Given two adjacent *coarse* centers a,b separated by L>=2 fine spacings,
let A and B be their fine link stars (all eight positive-link labels
whose unoriented endpoints include the fine center). For nondegenerate
fine side and distinct nonadjacent fine sites, A and B have disjoint
fine-link supports; they need not be disjoint sets of coarse
dependencies. Fix all fine links outside A∪B, and fix V=I. Apply one of
the four independent periodic fine site gauges: at each of the two
centers independently use I or -I, also I elsewhere. Each gauge acts
only within its own star. The four corner configurations with reference
U=I are legitimate points of the same fine support and one fixed V.
Every Wilson trace is unchanged, and every fine adjoint link is
literally unchanged (so also Q_f, the thermal AP adjoint stencil,
and its oriented Pf). No anti-periodic seam change is required.

By original labeled covariance, all site/bond likelihoods agree
tag by tag in the four corners. For flat pure gauge, every supported
predictor is its exact central coarse transport. Hence a coarse
edge e changes sign iff precisely one of its ends was flipped.
At z=beta_rep*penalty, log K differs by z times the sum of resulting
coarse signs; the normalizer cancels. For statuses u,v in {0,1},
let d_a,d_b be the incident degree in edge labels and m the number of
coarse positive labels joining a and b (count real labels, not
collapsed graph edges). The exact tied-boundary corner log ratio is
  log(H_uv/H_00) = -2 z [u d_a + v d_b - 2uv m].
Thus
  log(H_11 H_00/(H_10 H_01)) = 4 z m.
Nondegenerate coarse side >=3 gives m=1, while true finite 6→2
with L=3 gives d_a=d_b=8 and m=2. The exact fixture therefore has
  log(H_10/H_00)=log(H_01/H_00)=-16z,
  log(H_11/H_00)=-24z,
  log(H_11 H_00/(H_10 H_01))=8z.
This is a true fixed-terminal mixed difference in a direction with
ZERO Wilson and Pf mixed difference, not a law that omits them.
The same mixed difference on compact fine stars can couple parents
as far apart as L fine cells, just one coarse-edge step. Do not
translate that statement to an obstruction at arbitrarily many
coarse steps; the geometry tests the first edge, not a tail.

Point values suffice to falsify a pointwise common-gauge
cancellation. They need not themselves have positive Haar mass.
Under the strict minimum/Best admission at the flat assembly,
supported predictions remain continuous nearby (compact unique
minimizers and the strict branch margin); at fixed finite volume
continuity and the positive lifted Pf gap then give disjoint
paired positive-volume tubes with the log cross contrast arbitrarily
close to 4zm. This is still not a lower bound on a full-block
Dobrushin TV coefficient, let alone proof of failure of mixing: a
log oscillation lower bound is not a TV lower bound. In particular
this construction tests fine links altered by block gauge
reparametrizations, not two independently drawn Gibbs blocks.

**Smallest effective gauge quotient.** If all transformed fine
sites are noncenters, the induced coarse gauge is I and K as well
as Wilson/Pf is unchanged on the exact same fixed-V law. More
generally covariance permits a gauge h on coarse centers at fixed
V only if h_a V_e h_b^-1=V_e on every retained edge; at V=I this
requires a common center-frame rotation across each connected
retained component, not independent rotations of adjacent stars.
The relative rotation is coupled by the shared output edge.

An exact same-measure block procedure can integrate these relative
center frames rather than quotienting them as a symmetry. For two
adjacent centers, retaining each fixed V and all original labels,
the conditional Haar orbit weight is
  exp(z ReTr(g_a C_ab g_b^-1)/2 + endpoint external fields)
when V=I and there is one shared oriented edge; with parallel
positive labels keep each correctly oriented summand. Covariant
reparametrization only removes fields for edges actually Haar-
integrated at output: each such normalized noise kernel integrates
to one. As a negative check the two-star mixed log is exactly
zero if (and in this flat test only if, for z>0) *all* shared coarse
labels are Haar-marginalized; integrating unrelated labels cannot
remove it. W5 fixed-output evidence cannot silently use that
marginalization. This identifies the polymer/block edge that must be
priced in a valid orbit comparison, while the remaining gauge-class
outer distribution still needs its own same-law estimate.

