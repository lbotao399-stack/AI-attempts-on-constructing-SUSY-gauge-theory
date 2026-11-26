# Independent AI review of nine conditional October noise tails

Human operator Li Botao. Independent reviewer OpenAI Codex, 26 November 2026. Wilson–Majorana B08. Inputs are [the original product noise and tag likelihood][noise], [the joint Pfaffian polynomial and cap comparison][cap], [the deep-cell sign criterion][deep] and [the residual gauge mean][gauge].

**Conditional density.** Integrate the whole final-link field against the normalized second outgoing transition. At fixed original $U$ and full first tag (both site and bond tags), every first-step prediction is fixed. Under the absolute joint body, conditioning also on all intermediate links except a single $V_e$ leaves, relative to normalized Haar,
$$
\frac{ e^{-z\,\mathrm{price}(V_e\widehat V_e^{-1})}|P(V_e)|}
{\int e^{-z\,\mathrm{price}(W\widehat V_e^{-1})}|P(W)|\,dW}.
$$
Here $z\ge0$ is the first outgoing stiffness, $\widehat V_e$ is the tag's prediction, and $P$ is the original joint Pfaffian as a function of the one quaternion, with constant charge normalization. The per-bond Haar normalization and every other link's noise factor cancel. The bare Wilson or absolute bare-Pfaffian incoming law instead has a constant polynomial in $V_e$. For the absolute joint weight, augment the charged matrix by the two fixed negative auxiliary charge blocks to linearize its two quadratic block penalties. In each Pfaffian matching, a varying intermediate link belongs to just one final cell and every factor containing it uses one of that cell's twelve auxiliary coordinates. An adjoint link contributes quaternion degree at most two. Thus $\deg P\le24$ uniformly in the exterior. The normalized single-link estimate holds for exterior specializations of positive absolute marginal mass. If every fine patch passes, every positive-likelihood full tag also has positive conditional normalization over $V$: choose all intermediate links sufficiently close to their predictions. On this nonempty open set all cells pass and the joint Pfaffian is positive.

**Uniform tail.** With $t$ the angle of $V_e\widehat V_e^{-1}$, the fundamental chord squared is $2(1-\cos t)$ and its price is $1-\cos t$. Let $0<r\le\pi/2$ and $0<\eta<2$. In the cap $t\le r$ the price is at most $r^2/2$; on the tail with chord $>\eta$ it exceeds $\eta^2/2$. The one-link Haar comparison in the cited paper integrates the absolute value of the entire polynomial over the cap. For $d=24$, $n=48$, $\delta=r/[4(n+1)]$, its constant is
$$
c_{24}(r)=\frac2\pi\sin^2(r/2)\,\delta\,n!
             \left(\frac{\delta}{2\pi}\right)^n .
$$
Translating the target quaternion preserves degree and Haar measure. Comparing the tilted numerator to the capped denominator gives a conditional upper bound on the tail
$$
q(z)=\min\left\{1,c_{24}(r)^{-1}
 e^{-z(\eta^2-r^2)/2}\right\}.
$$
For any list of distinct intermediate links iterate the one-link estimate, conditioning on the exterior of the last link. All preceding tail indicators are measurable on that exterior at fixed $U$ and tags. Induction bounds their joint probability by $q(z)$ to the number of links. The intermediate links need not be independent under the absolute-Pfaffian reweighting.

For a fixed central nine-cell consider it and its eight distinct face-neighbors on the admitted tori. Suppose $j$ of those nine pass the fine patch test at the given $U$. For all nine cells to be bad, each of those $j$ cells needs a tail bond among its 216 internal intermediate links. These internal link sets are pairwise disjoint. The union bound and the preceding iterated estimate give
$$
\mathbb P(\mathrm{deep}\mid U,\mathrm{tag})\le
\min(1,216q(z))^{j}.
$$
In particular if every one of those fine patches passes the exponent is nine. Without conditioning, $p_{\rm deep}$ is bounded above by the probability that at least one of these nine fine tests fails plus $\min(1,216q)^9$. No decorrelation of fine plaquettes is used.

**Sign and signed mean.** At a globally fine-good $U$ the deterministic sign criterion implies
$$
\mathbb P(\operatorname{Pf}<0\mid U,\mathrm{tag})
\le \min\{1,V_2\min(1,216q)^9\},
$$
where $V_2$ is the number of final cells. For $z\ge1$ take $r=z^{-1/2}$. Since $\sin(r/2)\ge r/\pi$, $c_{24}(r)\ge C r^{51}$ for a fixed positive constant, hence $q(z)\le C^{-1}z^{51/2}e^{1/2-z\eta^2/2}$. Thus the sign probability tends uniformly to zero along any sequence with $z\to\infty$ and
$$
\limsup_{z\to\infty}\frac{\log V_2}{z}<\frac{9\eta^2}{2}.
$$
The bound concerns the full joint Pfaffian; the absolute weights define the probability used to count its negative sign. Summing the tags and integrating $U$ under the absolute law restricted to the globally fine-good event preserves the estimate. This event is gauge invariant because each plaquette chord is constant under conjugation. The restricted law has positive normalization, for instance on a neighborhood of the coherent identity configuration and compatible outgoing links. Both sign sectors inherit residual gauge invariance after the tag sum and fine-link integration, since the charge-compatible site rotations have determinant one. Consequently for the normalized signed mean on that restricted ensemble, the positive-part lower bound $1/8$, pointwise upper bound $4$ and negative absolute mass fraction $p$ yield
$$
\mathbb E_{\rm signed}\operatorname{Re}L_2
\ge\frac{(1-p)/8-4p}{1-2p}\,I>\frac1{72}I
\qquad(p<8/295).
$$
This holds eventually on the stated trajectories. Conditioning on an individual $U$ and tag proves the scalar sign bound, but does not by itself provide the residual symmetry for the matrix inequality. Fixing $V_2$ as a link field instead of integrating it introduces an extra transition factor in the one-bond density. A probability estimate for the globally fine-good event under the complete law is required to remove the fine restriction.

**Two available refinements.** All intermediate-link dependence is adjoint and hence invariant under quaternion negation. On a great circle the degree-$24$ polynomial has only even Fourier modes. After multiplication by $e^{24it}$ it is a degree-$24$ polynomial in $e^{2it}$. Repeating the same interpolation with 25 nodes gives a cap fraction at least $C' r^{27}$, since the node chords at doubled angle for nodes in $[r/2,r]$ are at least the original node chords. This improves the prefactor to $z^{27/2}$ with the same exponential rate. It is unnecessary for the stated strict limit.

For the sign-only event one may use a different geometric tolerance without changing either gauge kernel. Keep the original fine tests and allow intermediate chord $\eta'$; the verified good-cell form is then at least $c'=643/21600-\kappa/4-16\eta'$ in the joint squared norm, with $\kappa=173/2052000$. The fringe estimate gives a strictly positive joint form whenever no deep cell exists and $c'>33/2592$, since the remaining coefficients are $3/8$ and $1/2$ and $3Y_f^2\le 2B^2+32X_g^2+648W$. Thus the same sign and signed-mean argument applies with any fixed
$$
0<\eta'<\frac{643/21600-\kappa/4-33/2592}{16},
$$
including $\eta'=1/1024$. This refinement asserts the sign implication; the separate numerical spectral thresholds from the original classification are not needed.

**Fixed final gauge links.** Fix the two October patches and their branch hypotheses. Write $z_1,z_2$ for their two finite noise stiffnesses and retain $V_2$ for the number of final cells. Hold the final link configuration fixed in the canonical two-kernel density. Keep the first tag fixed while computing a one-intermediate-link conditional probability and sum all second tags inside $K_2^{\rm g}$. Let $b_2$ be a common upper bound, over single varied intermediate bonds, on the number of second-output bond factors deleted by the cited local comparison. These include every affected connector and every bond incident to a site whose frame or tag probability can change. For the fixed second patch the bound is independent of volume and final links. Each deleted factor is between $e^{-2z_2}/Z_2$ and $1/Z_2$, and in the remaining product each affected site tag sums to one. Therefore, for the fixed exterior, the supremum of the strictly positive summed second kernel over the varied link is at most $e^{2b_2z_2}$ times its infimum. [Finite affected-factor comparison][cap]

Insert this ratio in the numerator versus cap-denominator comparison. At $\eta'=1/1024$ the uniform one-link tail is at most
$$
q_{12}=\min\{1,\ e^{2b_2z_2}c_{24}(r)^{-1}
              \exp[-z_1((\eta')^2-r^2)/2]\}.
$$
A fixed globally fine-good $U$ and a positive-likelihood first tag still have positive normalization at every fixed final connection, since the summed second kernel is everywhere positive. The nine-distinct-link iteration and sign criterion give a conditional sign probability at most $\min\{1,V_2\min(1,216q_{12})^9\}$. Using $r=z_1^{-1/2}$, a sufficient condition for uniform convergence of this probability to zero is
$$
z_1\to\infty,\qquad
\limsup_{z_1\to\infty}
\left(\frac{\log V_2}{z_1}+18b_2\frac{z_2}{z_1}\right)
<\frac{9(\eta')^2}{2}=\frac9{2097152}.
$$
Indeed the logarithm of the uncapped bound is at most $\log V_2+18b_2z_2-9z_1(\eta')^2/2+(459/2)\log z_1$ plus a fixed constant. The joint strict margin absorbs this logarithmic term. The argument allows varying $z_2\ge0$ and admissible volumes along the sequence. After integrating the original fine variables on the gauge-invariant globally fine-good event and summing the first tags, the residual rotations fix the final links pointwise. The Jordan sign sectors are invariant and the signed-mean estimate above applies. Thus the restricted signed mean exceeds $I/72$ for all sufficiently large $z_1$ uniformly in the fixed final link configuration. No estimate on the unrestricted incoming rough gauge event is used.

This signed review independently checked the conditional law, the cap interpolation exponents, the distinct-link iteration, scaling and threshold arithmetic. No cluster computation or external posting was used.

[noise]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L74
[cap]: joint_pfaffian_boxes.md
[deep]: deep_bad_review.md
[gauge]: gauge_orbit_review.md
