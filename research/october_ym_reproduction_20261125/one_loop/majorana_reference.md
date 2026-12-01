# October transverse pole with one adjoint Majorana fermion

Signed independent calculation by OpenAI Codex, 2026-11-25. I read the October submission at Git commit `b379615f559643d30b49fb2e05e1efb83d755fc8`. Its `strolls` takes one half of the second derivative with respect to external momentum $t e_0$ of the transverse $(1,1)$ Hessian, with the incoming internal momentum $k$ held fixed. Its `cartWeight` is $(2\pi)^{-4}$. The October color direction is a source-unit generator $b$ and $T=\operatorname{ad}(b)$ has $\operatorname{tr}(T^2)=-G.\mathrm{casimir}$ for a simple source group. Below $C_A=G.\mathrm{casimir}$ is in this metric. [Bubbles.lean, tintTrace](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L14-L26) · [strolls and keelRay](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L154-L155) · [MomentumIntegral.lean, cartWeight](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L28)

## Lattice trace on the free Wilson reference

For a four-component loop momentum $q$, use $s(q)_\mu=\sin q_\mu$, $W(q)=\sum_{\mu,\,\mathrm{axes}}(1-\cos q_\mu)$ and $H_m(q)=|s(q)|^2+(W(q)+m)^2$ in the orthonormal lattice coordinate metric. The Wilson propagator numerator is $W(q)+m-i\gamma^\mu s(q)_\mu$. The stripped link vertex for polarization 1 and external momentum $t e_0$ is $V=\gamma^1\cos k_1-i\sin k_1$. Indeed the forward and backward hopping derivatives are $-(I-\gamma^1)e^{ik_1}T/2$ and $(I+\gamma^1)e^{-ik_1}T/2$. External displacement in axis 0 gives no phase in axis 1. The second hopping derivative has two sources on the very same link. For opposite external momenta its product of phases equals one, so this seagull has zero `strolls` coefficient.

Set $q=k+t e_0$, $a=\cos k_1$, $b_1=\sin k_1$, $w=W(k)+m$ and $w'=W(q)+m$. For the bubble part of the Hessian of $-\log\operatorname{Pf}(C D_W)$, Pfaffian differentiation supplies $+1/2$ multiplying the trace of the two propagators and vertices. Multiplication by $\operatorname{tr}(T^2)=-C_A$ supplies the remaining sign. Using the four-component spin trace gives the exact unintegrated bubble
$$
\frac{2C_A}{H_m(k)H_m(q)}
\left[
2a^2b_1^2-s(k)\cdot s(q)
+2a b_1^2(w+w')-(a^2-b_1^2)ww'
\right].
\tag{1}
$$
For a direct check let the two internal sine vectors provisionally be independent $x,y$. Minus one quarter of the spin trace of $(w-i\gamma\cdot x)V(w'-i\gamma\cdot y)V$ is
$$
2a^2x_1y_1-(a^2+b_1^2)x\cdot y
+2ab_1(wy_1+w'x_1)-(a^2-b_1^2)ww'.
$$
Set $x_1=y_1=b_1$, $a^2+b_1^2=1$ to obtain (1). The closed trace is over four spin components once; the Pfaffian contributes its single half.

## Homogeneous transverse pole

Write $B=|k|^2$ in the October Euclidean norm. At zero bare mass the homogeneous degree-two spin numerator in the square brackets of (1) is $2k_1^2-k\cdot q=2k_1^2-B-tk_0$. The leading continuum transverse Hessian is therefore
$$
2C_A\frac{2k_1^2-B-tk_0}{B(B+2t k_0+t^2)} .
$$
For $k\ne0$, extracting its coefficient of $t^2$ gives
$$
2 C_A\left[
\frac1{B^2}-\frac{2(k_1^2+k_0^2)}{B^3}+\frac{8 k_1^2 k_0^2}{B^4}
\right].
\tag{2}
$$
The source's pure-gauge `poleVec` is $4C_A[k_1^2/B^3-4k_1^2k_0^2/B^4-1/B^2]$. Adding the two in precisely its momentum routing cancels both the $k_1^2$ and mixed fourth-degree terms pointwise:
$$
\mathrm{poleVec}(k)+(2)
=-2C_A\left[\frac1{B^2}+\frac{2k_0^2}{B^3}\right].
\tag{3}
$$
Here $(2)$ denotes the matter function displayed in equation (2). The joint pole is strictly negative for all nonzero real $k$ when $C_A>0$. [Original pure pole](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L124-L128)

On the unit three-sphere the October lemmas `joy_two` and `joy_heights` give the angular averages $\langle k_0^2\rangle=\langle k_1^2\rangle=1/4$, $\langle k_0^2 k_1^2\rangle=1/24$. The sphere area is $2\pi^2$. For $0<\mu\le1$ the resulting logarithmic coefficients in the shell $\mu<|k|\le1$ are
$$
\begin{aligned}
(2\pi)^{-4}\int_{\mu<|k|\le1}(2)\,\mathrm d^4 k
 &=\frac{C_A}{12\pi^2}\log(1/\mu),\\
(2\pi)^{-4}\int_{\mu<|k|\le1}(3)\,\mathrm d^4 k
 &=-\frac{3C_A}{8\pi^2}\log(1/\mu).
\end{aligned}
$$
The pure coefficient in `poleSpin` is $-11C_A/(24\pi^2)$. For the October $SU(2)$ generators $C_A=8$, whereas $T=\operatorname{ad}(-i\sigma_3/2)$ in the Wilson unit-Cartan calculation has $-\operatorname{tr}(T^2)=2$. Thus (2) gives $1/(6\pi^2)$ in the Wilson $1/g_a^2$ Hessian, and $2/(3\pi^2)$ in the October $\beta=4/g_a^2$ normalization. The joint October shell coefficient is $-3/\pi^2$. These agree with the independently derived position-space annular moment and the PR #111 correction to the gauge-action parameters. [October poleSpin](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L326-L338) · [PR #53 signed matter result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/65d1dfc/n1/research/october_ym_majorana_20261124/october/signed_matter_polarization.md) · [PR #53 source color metric](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/65d1dfc/n1/research/october_ym_majorana_20261124/october/su2_dimension_and_trace.md) · [PR #111 exact normalization patch](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0d6283e/n1/research/october_rg_inheritance_audit_20261125/patches/pr53_beta_normalization.patch)

## Absolute lattice remainder and a free infrared regulator

Let $r=|k|$ and $|t|\le r/2$ with $r$ sufficiently small. For $m=0$ the exact numerator in brackets in (1) differs from $2k_1^2-k\cdot q$ by a remainder whose first $j=0,1,2$ derivatives in $t$ have absolute value at most $C r^{4-j}$. The sine components have cubic errors, $a^2-1$ has a quadratic zero, and each $W$ has a quadratic zero. Similarly $H_0(q)-|q|^2$ and $H_0(k)-r^2$ have fourth-order errors with the corresponding derivative bounds. The inequalities $H_0(q)\ge c|q|^2$ and $r/2\le |q|\le3r/2$ permit division. Rescale $k=r n$, $t=r z$ with $|n|=1$, $|z|\le1/2$. The scaled bubble $r^2$ times (1) then differs from its scaled continuum bubble by at most $C r^2$ through two $z$ derivatives. Undoing the scaling gives for the coefficient $[t^2]$ in (1)
$$
\left|[t^2](1)-(2)\right|\le C r^{-2}.
$$
This is integrable in dimension four. On the rest of the compact Brillouin zone all derivatives are bounded, since the massless Wilson denominator has its only zero at $k=0$. The massless shell logarithm in the actual free lattice kernel consequently has a uniformly bounded remainder.

There are also explicit bounds of the form used in October's `Waves1` and `Waves2` for the *mass-regulated free Wilson* expression. Take $m=\mu\in(0,1]$. Since $W\ge0$ and $H_0(k)\ge c|k|^2$ throughout the centered Brillouin cube,
$$
H_\mu(k)\ge c'(|k|+\mu)^2.
$$
For derivatives up to order two, the inverse Dirac symbol at $k$ has norm bound $C_j/(r+\mu)^{1+j}$ by repeated inverse differentiation; the first two derivatives of the Dirac symbol are bounded. The vertices in this transverse component do not depend on $t$. This gives the global $C/(r+\mu)^4$ bound for $[t^2](1)$. For $\mu\le r\le1$ set $\delta=\mu/r$ in the preceding rescaling. In the denominator $H_\mu(r n)/r^2$ the leading mass correction is $\delta^2$ and the cross term from $2\mu W/r^2$ is bounded by $C r\delta$. In the numerator divided by $r^2$ each term containing a mass beyond its homogeneous massless value is bounded by $C(r\delta+\delta^2)$, as are its first two rescaled derivatives. The scaled denominators are bounded away from zero uniformly for $0\le\delta\le1$, $|z|\le1/2$. This proves
$$
\left|[t^2](1)-(2)\right|
\le C\big(r^{-2}+\mu r^{-4}+\mu^2 r^{-6}\big)
\le C'\big(r^{-3}+\mu^2 r^{-6}\big).
$$
Enlarging $C'$ covers the region $1\le r\le2\pi$ by compactness. Integrating the shell remainder costs a bounded constant uniformly in $\mu$, and the inner ball costs at most $C\mu^{-4}$ times its four-volume. Thus the full free positive-mass Brillouin integral equals the massless logarithmic coefficient times $\log(1/\mu)$ with a uniformly bounded error. This choice of regulator belongs to the free reference. For the actual coarse-step Majorana covariance, identifying the source's infrared parameter and obtaining the corresponding two majorants require the blocked action, its determinant insertions and their bounds. [October two majorants](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L276-L280) · [Their annulus integration](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L344-L347)

I independently checked the exact four-component Wilson numerator for independent sine vectors, the half-second derivative giving (2), and the cancellation (3) with SymPy in the project's existing Euclidean spin frame.
