# Sharp threshold for a spatially varying physical topological source

Use the genuine unconditioned [native scalar-mass and complete finite-source law](all_mass_physical_source_profiles.md) on the physical four-torus, with the same rows, cutoff, $Q_N$ and mass coefficient $\alpha\in[0,+\infty]$. For a fixed real continuous physical function $z$ tilt the gauge law by $\exp(\int z\,\mathrm dQ_0/g_N^2)$, using the original unshifted Chern measure.

* If $\|z\|_\infty<8\pi^2+2\alpha$, the logarithm of the unconditioned normalized moment multiplied by $g_N^2/Q_N$ tends to zero. The newly normalized tilted law has the joint good rate from the source theorem minus $\int z\,\mathrm d\nu$ throughout its finite domain, and infinite rate outside. This includes every bounded real continuous tilt at $\alpha=+\infty$, where the finite-rate signed profile is zero.
* At $\|z\|_\infty\le8\pi^2+2\alpha$, the same logarithm multiplied by $g_N^2/V$ tends to zero, including critical equality.
* If $\|z\|_\infty>8\pi^2+2\alpha$, the limit with factor $g_N^2/Q_N$ is $+\infty$, and the lower limit with factor $g_N^2/V$ is strictly positive. A strict violation on any physical open patch suffices, even when the tilt changes sign.

**Uniform high-action control.** Suppose $\|z\|_\infty=M>0$ and fix $\delta>0$. Choose a smooth real physical test $f$, $\|f\|_\infty\le1$, with $\|z-M f\|_\infty\le\delta$. Put $Y=|\int f\,\mathrm dQ_0|$. By the original Chern variation and [shifted transgression](unshifted_physical_charge_transfer.md),

$$
 \int z\,\mathrm dQ_0\le M Y+C\delta S_g,\qquad
 8\pi^2 Y\le (1+C_f/N) S_g .
$$

For every fixed $A>0$, [the sharp chiral flux bound](logarithmic_chiral_projector_flux.md) gives $n(N^{-A})\ge4Y-C_{A,f}N^3(1+\log N)^2$ uniformly on the whole gauge domain. Indeed the absolute smeared signed low projector mass is at most the full rank for $\|f\|_\infty\le1$. The additive error is $o(Q_N)$ also on the smallest stated dilute scales.

For finite $\alpha>0$ take $AK>\alpha$ and use the original [positive-mass heat upper](massive_logarithmic_signed_profile.md). With $b=N^{-A}$, its coefficient $p_N=g_N^2\int_1^\infty e^{-(b^2+m_N^2)t}\,\mathrm dt/t$ tends to $2\alpha$. The subtraction and the norm-to-vacuum bound in the all-mass theorem give, everywhere,

$$
 g_N^2\log\|P_{U,m_N}\|_t\le -p_N Y+o(Q_N).
$$

The unrestricted short heat bound contributes $C Vg_N^2=o(Q_N)$. At $\alpha=0$ take $p_N=0$ and use just that unrestricted heat bound and the same pointwise source comparison. At $\alpha=+\infty$, for every chosen fixed $A$ eventually $m_N\le b$. The all-mass bordered bound gives the same inequality with $p_N=-2g_N^2\log(2Cb)\to2AK$. Indeed the rank defect costs at most $O_A(h_N)$ in the scaled logarithm, and all remaining exterior factors are $o(Q_N)$ by the row hypotheses. Thus this endpoint allows any prescribed limiting screening coefficient $2AK$.

In the strict subcritical case choose $A$ at the infinite endpoint, then $\delta$ and $\gamma>0$, so that for large $N$

$$
 -S_g+\int z\,\mathrm dQ_0+g_N^2\log\|P_{U,m_N}\|_t
                         \le -2\gamma S_g+o(Q_N).
$$

This follows directly from the previous inequalities since $(M-2\alpha)_+<8\pi^2$ at finite $\alpha$. For $M=0$ the unrestricted border or mass bound gives the same conclusion directly. Retain $\gamma S_g$ in the exponent to integrate the original independent Haar plaquettes. Its resulting leading power cancels against the rooted lower for the original vacuum partition; the cost is $O_{\gamma,K}(V+|\log g_N|+\log N)=o(Q_N/g_N^2)$, and the full norm partition has the same scaled normalization. The other $\gamma S_g$ supplies a tilted action tail outside $S_g\le c Q_N$ bounded at exponential rate by $-\gamma c$. Thus the tilt is exponentially tight despite its unbounded action on the space of signed measures. On every such sublevel its normalized exponent is a continuous bounded linear functional of the charge profile. The joint LDP there, local lower estimates, and the high-action bound give the tilted normalization and rate. More explicitly one may truncate the linear functional at $\pm Cc$ on profile space; the mass outside $S_g\le cQ_N$ for the true tilt vanishes at arbitrarily high exponential cost, and compact covering on the sublevel gives the upper. The infimum of the tilted rate is zero by $\mu(T^4)\ge8\pi^2\|\nu\|_{\rm TV}$ and the zero pair. The open lower follows by restricting to a weak neighborhood where the linear functional is within any prescribed tolerance of its target. The same strict margin bounds both total variations on tilted sublevels, giving goodness.

At critical equality with finite $\alpha$, the same deterministic inequalities give an upper $[C\delta+o_f(1)]S_g+o(Q_N)$ in place of $-2\gamma S_g+o(Q_N)$. Since $S_g\le C V$ uniformly, the Haar integral is bounded by its total probability. The full normalization has $g_N^2\log Z/V\to0$ by the same rooted comparison and $g_N^2|\log g_N|\to0$. Let $\delta\downarrow0$ after taking the upper limit. For the lower, a weak neighborhood of zero with $|\int z\,\mathrm d\nu|<1$ has zero lower cost at dilute speed. Its contribution has nonnegative lower rate on the intensive scale. This proves critical equality there.

**Strict violation.** For $M>8\pi^2+2\alpha$ take a point $x$ of strict violation and either sign in agreement with $z(x)$. The admissible profile $\nu=c\operatorname{sign}(z(x))\delta_x$, $\mu=8\pi^2 c\delta_x$, $c>0$, satisfies

$$
 \int z\,\mathrm d\nu-I(\nu,\mu)=c(|z(x)|-8\pi^2-2\alpha)>0 .
$$

The open lower on a neighborhood preserving this margin gives the same lower on the normalized log moment. Let $c$ increase after the cutoff limit; this proves divergence on every allowed dilute scale. To verify strict positivity on the intensive scale, suppose its scaled log moment $a_N=(g_N^2/V)\log\mathbb E\exp(\int z\,\mathrm dQ_0/g_N^2)$ tends to zero along a subsequence. Its lower limit is nonnegative by the zero-profile argument. On that subsequence take a new dilute scale equal to $V$ times the square root of the maximum of $g_N^2$, $|a_N|$, $h_N/V$, and $g_N^2 h_N\log(1+tM_N^2)/V$. These quantities tend to zero and the new scale satisfies all source and running assumptions. The same original moment multiplied by $g_N^2$ and divided by this scale tends to zero, contradicting the just-proved dilute lower. This proves the strict intensive lower for a spatially varying source without an imposed charge window.

**Different dilute pressures at critical equality.** Fix $0<\alpha<\infty$ and a continuous real $z$ with $\|z\|_\infty=8\pi^2+2\alpha$. Already with no external fermion rows there exists a sequence $g_N^2|\log m_N|\to\alpha$ on which the dilute critical pressure can tend to zero, any prescribed finite positive value, or infinity, depending on the allowed external scale. To construct it, set $\alpha_j=\alpha-\min(\alpha/2,1/j)$ for positive integers $j$. At the scalar mass $m_N=\exp(-\alpha_j/g_N^2)$ with $j$ held fixed, $z$ strictly violates the threshold. By the preceding intensive lower there are $c_j>0$ and $N_j$ such that $a_N\ge c_j$ for all $N\ge N_j$ at that choice of mass. Increase each $N_j$ successively to make them strictly increasing and ensure $c_j/g_N^2\ge j^2$ on its entire tail. Use that mass with $j$ on the block $N_j\le N<N_{j+1}$. This single sequence has limiting coefficient $\alpha$. Its intensive pressure $a_N$ tends to zero by critical equality, while $a_N/g_N^2\to\infty$ by construction.

The external scale $Q_N=V\sqrt{a_N}$ then gives a dilute pressure tending to zero. For fixed $d>0$ take $Q_N=Va_N/d$, giving dilute pressure exactly $d$ on the assembled tail; $Q_N=V\sqrt{a_Ng_N^2}$ instead gives divergence. In each case $Vg_N^2\ll Q_N\ll V$. This exhibits the dependence at criticality on the rate of mass removal and the specified observation scale, within the same original vacuum law.
