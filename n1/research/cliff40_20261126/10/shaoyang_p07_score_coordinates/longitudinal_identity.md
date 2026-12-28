# A sparse two-score identity in longitudinal gauge directions

Operator: Shaoyang Guo. Authors: OpenAI ChatGPT GPT-6 Astra Pro,
`/root` and `/root/physical_scores`. This is a supplementary actual-law
identity; it does not change the score coordinates in the full C15 norm.

## 1. Exact scope and inputs

Use the same positive-body tagged probability `nu_V=mu_V/Z(V)` as
[score_coordinates.md](score_coordinates.md), with `Z=rho_(k-1)(V)`.
Assume the actual incoming body is gauge invariant, and the inherited
`S.patch.Branches S.kernel G` hypothesis holds. The bare Wilson input
used in #249 has the required gauge covariance. Fix a scalar,
V-independent, gauge-invariant amplitude `F=1_E f`, with

\[
 M_E=\int 1_E|f|\,d\nu_V<\infty .
\]

The fixed rough event E must itself be gauge invariant here. Arbitrary
tag-reading events are handled in [conditional_tags.md](conditional_tags.md),
not silently included in this restricted Ward statement.

A physical example is `f=tr D'_(XX)` with the original
`D'=3I-3Q(D_W+Q^T Q)^(-1)Q^T`, tracing all twelve retained spin/color
coordinates at X. It is an invariant contraction of the physical Schur
kernel, not a replacement for its complete coefficient norm. For the
first-step domain of #249, `M_E<=12(3+648) q_E=7812 q_E`, with the actual
`q_E=mu_V(E)/Z(V)`. The mixed and original-source contact kernels remain
in the main packet; this particular scalar Ward identity addresses one
minimal representative only.

Gauge covariance of this example follows directly from
`D_W(U^g)=R_g D_W(U) R_g^(-1)` and
`Q(U^g)=R_coarse Q(U) R_g^(-1)`. The orthogonal adjoint matrices give the
same transformation for M and its inverse, hence conjugation of
`D'_(XX)`. Wilson plaquette traces and the oriented Majorana body are
gauge invariant (`det R_g=1`). Periodic color gauge transformations
preserve the original thermal fermion seam.

The gauge kernel input is the actual theorem `StepData.covary` in
`YM/Branch/Covariant.lean`, at
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
Git blob `175cb5db81464f02aefeec760e7d186569fa6493`.
Its proof keeps every tag unchanged: likelihood is gauge invariant
tag by tag and prediction transforms at its coarse endpoints.
Together with Haar invariance and the physical body this proves

\[
 Z(V^g)=Z(V),\qquad \mathbb E_{\nu_{V^g}}F
       =\mathbb E_{\nu_V}F .                         \tag{L1}
\]

Every coarse gauge transformation has a periodic fine lift whose values
at `S.ratio.embed` are the specified coarse values. No change of prior,
absolute Pfaffian, removal of rough fields, or gauge fixing is used.

## 2. The longitudinal score and its mandatory contact

Let x,z be coarse sites, A,B fixed unit color directions, and set

\[
 g_y(t,u)=e^{u\,1_{y=z}\operatorname{colorMat}(B)}
          e^{t\,1_{y=x}\operatorname{colorMat}(A)},
 \qquad V_b(t,u)=g_{b_-}(t,u)V_b g_{b_+}(t,u)^{-1}.
\]

Repeated sites and the displayed generator order are retained. Write
`c=beta*S.kernel.penalty` and let `s_b(A)` be the original left-link
score. The first derivative of the same log noise is

\[
 J_x(A)=\sum_{b:b_-=x}s_b(A)
        -\sum_{b:b_+=x}s_b(\operatorname{Ad}_{V_b}A).  \tag{L2}
\]

Define the second contact by its actual orbit chart, rather than by
holding the incoming direction in (L2) fixed:

\[
 H_{xz}(A,B)=\partial_t\partial_u
       \log\operatorname{noise}(Q,V(t,u))\big|_0 .    \tag{L3}
\]

For an ordinary oriented bond from x to z with x distinct from z, its
contribution is
`-(c/2) Re tr[colorMat(A) V_b colorMat(B) Q_b^(-1)]`.
The reverse orientation and coincident sites follow the original ordered
product, without commuting matrices. More generally put
`n_(xb)=1_(x=b_-)+1_(x=b_+)`. Leibniz differentiation and the unitary
trace bound give

\[
 |H_{xz}(A,B)|\le c\sum_b n_{xb}n_{zb}.             \tag{L4}
\]

The two incidences of a periodic self-loop count separately. In
particular `H_xz=0` whenever x,z are distinct and share no coarse bond.
The proof is pointwise for every actual prediction and tag, including
rough fields.

Differentiate the normalized identity (L1) in the displayed chart.
The bounded scores justify both derivatives under the actual integral,
and the denominator responses give exactly

\[
 \boxed{\operatorname{cum}_{\nu_V}(F,J_x(A),J_z(B))
       =-\operatorname{Cov}_{\nu_V}(F,H_{xz}(A,B)).}  \tag{L5}
\]

Also `E_nu J_x=0`, by applying the first derivative to Z. Equation (L5)
is therefore an exact sparse identity for the actual two-score tensor in
longitudinal directions. Dropping H would turn it into a false zero
statement on neighboring or repeated sites. The original finite-volume
normalizer has been differentiated, not discarded.

## 3. Quantitative position sum and its remaining volume loss

For nonnegative site weights w_x, covariance and (L4) imply

\[
 \sum_{x,z}w_xw_z
  |\operatorname{cum}_{\nu_V}(F,J_x(A),J_z(B))|
 \le2c M_E\sum_b(w_{b_-}+w_{b_+})^2 .               \tag{L6}
\]

For unit weights this is `8c N M_E`, where N is the actual number of
positive coarse bonds, including periodic multiplicity. Thus this part
has one free bond sum, rather than two free site sums. It is still
extensive. A complete output support assignment still costs
`exp(a_s coverNumber(B,Lambda))`, and summing source roots still costs
their actual count. Gauge invariance of the answer does not make its
dependence on V local.

This does not bound the original absolute sum over all bond-score
components. The map from bond scores to J is a signed divergence, has a
nontrivial kernel, and supplies no inverse estimate for that absolute
norm. For example, even at V=identity a nonzero constant flow around a
periodic cycle has zero divergence. The ordinary score coordinates,
their colors, and all transverse contributions remain in the other
notes and in the unresolved C15 supplier.

## 4. Exact verification and limit of the check

`verify_longitudinal.py` expands the two-parameter SU(2) orbit using
rational unit quaternions and commuting square-zero parameters. It
checks the ordered mixed contact, incoming adjoint sign, vanished
disjoint contact, repeated vertices, self-loops and periodic incidence
counts. Noncommuting generator order has a negative control.

These finite checks test the local algebra and the bound's combinatorics;
they do not numerically integrate the physical gauge law. The arbitrary
finite-lattice identity (L5) is the analytic change-of-variables proof
above, using the explicitly pinned kernel covariance theorem. No new
Lean proof or external human review is claimed.
