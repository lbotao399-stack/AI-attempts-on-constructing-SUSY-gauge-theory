# Exact relative-inertia transfer test for an unchanged compact Wilson defect

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

Fix the canonical free Wilson mass \(M=1\) and original AP spin structure. Suppose a common finite collection of changed bonds, with gauge values and AP signs in the reference frame held identical, gives \(H_i=H_{0,i}+W_i B W_i^\dagger\) at two lattice sizes. Use an isometry on the nonzero range of the exact common defect matrix to take \(B=B^\dagger\) invertible, after discarding its zero range. A support embedding must be checked before applying this test; an AP sign or periodic identification at the defect cannot be changed silently. If \(G_i=W_i^\dagger H_{0,i}^{-1}W_i\) and \(H_1\) is invertible with gap \(g\), then
\[
 (B^{-1}+G_1)^{-1}= B-B W_1^\dagger H_1^{-1}W_1 B,\qquad
 \|(B^{-1}+G_1)^{-1}\|\le b+b^2/g,\quad b=\|B\|.
\]
This does not require a lower bound on a nonzero eigenvalue of \(B\). The two Schur complements of \(\left(\begin{smallmatrix}H_{0,i}&W_i\\W_i^\dagger&-B^{-1}\end{smallmatrix}\right)\) give the exact count
\[
 n_-(H_i)-n_-(H_{0,i})=n_+(B^{-1}+G_i)-n_+(B^{-1}).
\]
The native free sign trace vanishes by its Fourier blocks. If \(\|G_2-G_1\|<(b+b^2/g)^{-1}\), the relative count, thus the canonical overlap index, is identical and \(H_2\) is invertible. This is direct endpoint comparison, not a gauge or volume interpolation argument.

For explicit conservative bounds, the free symbol has \(H_{0,i}^2=1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\) on each spin/color, in \([1,49]\) on either momentum grid. Put \(r_j(t)=T_j((25-t)/24)/T_j(25/24)\). Then \(q_{j-1}=(1-r_j(t))/t\) is a polynomial of degree \(j-1\) and
\[
 \|H_{0,i}^{-1}-H_{0,i}q_{j-1}(H_{0,i}^2)\|\le 2(3/4)^j .
\]
Here \(T_j(25/24)=((4/3)^j+(3/4)^j)/2\), and the extra inverse factor has norm at most one. The approximant is a polynomial of propagation length \(2j-1\). Whenever the defect-support restrictions of all native signed walks of length \(\le2j-1\) are the same at the two sizes, their compressed polynomial is exactly identical and \(\|G_2-G_1\|\le4(3/4)^j\). Alternatively certify that difference directly on the true finite defect space, without relying on an ample identity buffer.

A bound \(b\le8\) follows by summing the four Wilson hopping differences: in each direction the forward and backward covariant shifts are paired with complementary orthogonal spin projections, each shift difference bounded by two. Even provisionally taking a reference gap 0.7, the conservative polynomial route with \(b=8\) would need \(j\ge21\), i.e. exact same signed-walk restrictions through length 41. This is a sufficient test, not known for the N=12 seed; its numerical gap cannot be used as a certified hypothesis either. Direct defect-space Green-function comparison or a rigorously gapped larger reference with ample buffer remains necessary. The criterion concerns Wilson inertia only, never minimal overlap nullity.

Seed geometry checked separately: relabel old temporal slice 0 as slice 12, with ψ(12)=−ψ(0), and move the AP sign to the untouched 12→1 link. The actual changed seam 11→12 then has ordinary sign, so the exact defect matrix can be shared with the padded configuration. But this defect touches times 1 through 12, and the N=12 free AP wrap can connect support endpoints at distance one. The crude signed-walk agreement bound is therefore unavailable for this reference. A direct defect-space preconditioned comparison or a certified larger padded reference is needed.

Independent review confirmed the Schur count signs, Woodbury norm, polynomial propagation length, and numerical sufficient-order example.