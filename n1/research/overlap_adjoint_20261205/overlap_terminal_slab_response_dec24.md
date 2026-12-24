# Averaged slab response in the exact massless terminal-top law

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, C14.2 and C18. Li Botao, operator. OpenAI Codex GPT-6 /root. Input main **47b9693c5055198d399c2acad3f958932a399cb2**, 24 December 2026 Pacific time. The missing estimates are the fixed-grid low matrix elements and the massless terminal vacancy.

Keep [the complete physical top](terminal_normalization_equivalence.md) of the [December 16 normalization problem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_normalization_dec16.md). Use $N=32b$, $b=3^i$, $V=N^4$, $\beta/\log N$ in a positive compact interval, $\ell=1+\log\beta$, the original smooth gauge product $d\mu_\beta$, one positive adjoint Majorana power, periodic gauge and spatial spin and antiperiodic time. Write $Q$ for the fixed original transported rows, $P=Q^\dagger Q$, $r=12\cdot32^4$ and $t_b=2/(b-1)$. The contact-stripped top weight is $p_c=(1+t_b)^{-r/2}|\det(D+t_bP)|^{1/2}$, with $Y(1)=\int p_c\,d\mu_\beta/Z_0\ge1$, where $Z_0$ is the original massless vacuum integral. Denote by $P_{\rm top}$ the probability proportional to $p_c\,d\mu_\beta$. Neither the grid nor this density moves when a slab or a spectral height is chosen.

## 1. A logarithmic moment in massless vacuum units

Put $A=\Gamma D$, the Hermitian half overlap, so $A^2=D^\dagger D$. Take $s$ to be the reciprocal of the largest dyadic length through $\beta^{19/25}$ and $\epsilon=10^{-8}$. Use the same scalar $f_s$ and trace $F_s$ as in [joint pressure (1)–(2)](overlap_joint_pressure_dec24.md):

$$
 f_s(x)=\frac14\left[\log(x^2+s^2)
        -\frac{s^2}{x^2+s^2}-\frac12\left(\frac{s^2}{x^2+s^2}\right)^2\right],
 \qquad F_s=\operatorname{Tr}f_s(|D|).
$$

Fix $B>b_0>0$, taking $b_0$ small enough that $t_b\le 2e^{-b_0\beta}$ eventually, and set $z=2e^{-b_0\beta}$. For any height $e^{-B\beta}\le y\le z$ and
$$
 \Phi_s(w)=-\log\left(1-\frac{s^6}{(w+s^2)^3}\right),\qquad w>0,
$$
we obtain for cutoff-independent constants $C,c>0$,
$$
 \boxed{\displaystyle
  Z_0^{-1}\int p_c\exp\big[c\operatorname{Tr}\Phi_s(A^2+y^2)\big]\,d\mu_\beta
                 \le\exp(CV\beta^{-3-2\epsilon}).}                   \tag{1}
$$

For the proof use $\widetilde p_z=|\det(A^2+z^2)|^{1/4}$ solely as a fieldwise comparison. The matrix $(A^2+z^2)^{-1/2}D$ is a contraction, and adding $t_b(A^2+z^2)^{-1/2}P$ has rank at most $r$ and norm at most $t_b/z\le1$. All but its largest $r$ singular values are at most one by rank interlacing, and each of the largest $r$ is at most $1+t_b/z$. Therefore
$$
 p_c\le \left(\frac{1+t_b/z}{1+t_b}\right)^{r/2}\widetilde p_z.
$$
This is the same relative-determinant argument used with a selected slot list in [the deep-count estimate](overlap_terminal_weighted_deep_count_dec24.md). It applies when $p_0$ vanishes.

For an eigenvalue $x\ge0$ of $|D|$, put $u=s^2/(x^2+z^2+s^2)$. The positive log series gives
$$
 \Phi_s(x^2+z^2)
 =\sum_{j\ge1}\frac{u^{3j}}{j}
 \le 3\sum_{j\ge3}\frac{u^j}{j}
 =12\left[f_s(\sqrt{x^2+z^2})-\frac14\log(x^2+z^2)\right].
$$
The derivative of $f_s$ in its squared argument is at most $3/(4s^2)$ by [flow comparison (2)](overlap_thermal_flow_comparison_dec24.md). Thus
$$
 p_c\exp[\operatorname{Tr}\Phi_s(A^2+z^2)/12]
                 \le \exp[F_s+9Vz^2/s^2+(r/2)\log(1+t_b/z)].
$$
For $x\ge z$ use $x^2+y^2\ge(x^2+z^2)/2$ and $\Phi_s(w/2)\le C\Phi_s(w)$, with an absolute constant by scaling $w$ by $s^2$ and inspecting both ends of the positive continuous ratio. For $x<z$, use $\Phi_s(x^2+y^2)\le\log(1+s^2/y^2)\le C_B\beta$ and $\Phi_s(x^2+z^2)\ge\log(s^2/(6z^2))\ge c_{b_0}\beta$ for large cutoff. These comparisons hold also at $x=0$. Choose $c$ in (1) accordingly. Use [folded vacuum (4)](overlap_folded_vacuum_dec24.md), which holds for the compact range of $\beta/\log N$ stated here. With its event $\mathcal G$, the lower integral in [flow comparison §1](overlap_thermal_flow_comparison_dec24.md) has denominator $Z_0$ and bounds $\nu_s(\mathcal G)\int e^{F_s}\,d\mu_\beta/Z_0$ by $\exp(CV\ell(s^4+r_{\rm coarse}^{-4}))$, where $r_{\rm coarse}$ is the ternary length in the floor estimate. Combining the two bounds gives $\int e^{F_s}\,d\mu_\beta/Z_0\le e^{CV\ell^C\beta^{-3-3\epsilon}}$. The remaining terms are smaller, and $r$ is fixed. This proves (1).

## 2. Coupled changes to a thin slab

Let $d=\lceil C_1\beta/s\rceil$ with a sufficiently large fixed $C_1$. For each of the $N$ possible starts $j$ in any selected axis, take a slab of at most $d$ consecutive slices starting there. For that start take **any** coupling of two $P_{\rm top}$ fields agreeing off the bonds incident to the slab. At a fixed height as above put $T_y=y(A-\mathrm i y)^{-1}$, with prime for the second field. Then

$$
 \boxed{\displaystyle
 \frac1N\sum_j\mathbb E_j\|T_y'-T_y\|_{\rm HS}^2
                \le C N^3\beta^{-56/25-2\epsilon}.}                  \tag{2}
$$

The estimate also holds for either Hermitian part, including $y^2/(A^2+y^2)$. It is an average over possible starts in the one original top law, with arbitrary stated couplings. The Hilbert–Schmidt norm has no volume divisor.

To prove (2), use the fieldwise rank decomposition of [slab response §§1–2](overlap_thermal_probe_response_dec24.md), with $s$ in place of $\omega$ and $y$ in place of its spectral height. Its inverse split [compression (3)](overlap_thermal_probe_log_dec24.md) applies to this scale by the uniform Wilson exponential kernel, as in [joint cut §2](overlap_joint_cut_dec24.md). In detail, with the slab enlarged twice by $d$ as in the response proof, let $I_j$ be the larger set of sites. For the first field let $M_j$ be the restriction of $A^2+y^2$ to those sites and slots. The pointwise exceptional rank in the response proof is at most $C\operatorname{Tr}\Phi_s(M_j)/\beta$, and likewise for the second field. The unweighted and weighted inverse split both keep a part of norm at most $C s^{-2}e^{b_0\beta/8}$. The site separation is $d$. Thus the retained squared errors are bounded by a constant times
$$
 N^3 d\,s^{-8}e^{b_0\beta/2}y^2+V e^{-c'd}y^{-2},
$$
as in the cited fieldwise resolvent proof. Both are smaller than the right side of (2). This use does not invoke the homogeneous-mass expectations in the response note.

The convexity of $\Phi_s$ gives a bound on $\operatorname{Tr}\Phi_s(M_j)$ by the sum over sites in $I_j$ of the diagonal spin-color trace of $\Phi_s(A^2+y^2)$. This is scalar Jensen in each normalized eigenvector of $M_j$. Each site lies in at most $Cd$ of the enlarged slabs. Hence the expected rank averaged over starts is at most
$$
 \frac{Cd}{N\beta}\mathbb E_{\rm top}\operatorname{Tr}\Phi_s(A^2+y^2)
        \le C N^3\,\frac d\beta\,\beta^{-3-2\epsilon}
        \le C N^3\beta^{-56/25-2\epsilon}.
$$
For the first inequality after the trace use (1) divided by $Y(1)\ge1$ and Jensen. Both coupled fields have the same marginal at every start, so their ranks have the same averaged upper bound. This proves (2).

One can also read $y(A+t_b\Gamma P-\mathrm i y)^{-1}$ in (2), including all the transported images in the shift. The shift is Hermitian by the existing chirality relation of $P$. Its resolvent difference from $T_y$ at one field has rank at most $r$ by the inverse identity and norm at most two. The two squared errors cost at most $Cr$, absorbed in (2) at this fixed terminal rank. This is still a positive-height reading; the original $P_{\rm top}$ in (1)–(2) has no auxiliary mass or spectral height.

## 3. The one-power variance and the remaining step

For two conditionally independent fields given the whole slab exterior $\mathcal G_j$, half of the squared difference in (2) is the mean squared Hilbert–Schmidt fluctuation about the $\mathcal G_j$ conditional mean. If $\mathcal F_j\subseteq\mathcal G_j$ is coarser physical information and the predictor is $\mathcal F_j$-measurable, the further terms are the square of the discarded difference of conditional means and the squared coarse prediction error. This is the same orthogonal [one-power budget](overlap_two_list_forward_gate_dec22.md). Estimate (2) controls the first term averaged over starts. It does not pay for either of the further terms.

In particular the square root of the averaged squared cost after division by $N^3$ is $O(\beta^{-28/25-\epsilon})$. Its numerical sum over $O(\beta)$ such terms is $O(\beta^{-3/25-\epsilon})$. Applying that sum along the actual blocking filtration would require geometric control of the allowed starts, the discarded means and the changes of the transported rows. These are not part of (2). The estimate also supplies no pressure control on an individual low quartet, no terminal quadratic gap, no uniform $Y(1)$, no critical trajectory and no score change. Exact zeros, thermal resonance and charged saturation remain in the gauge law and in the spectral trace in (1).

Replay the companion checker from the repository root with `python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_terminal_slab_response_dec24.py`.
