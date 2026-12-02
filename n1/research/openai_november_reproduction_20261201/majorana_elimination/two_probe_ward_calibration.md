# The mass and current calibration on two original clover probes

Keep the full spatial sum, the original signed measure on the thermal torus, $\beta=4\log N$, and the [native two-projection renormalization condition][rc]. Let $u=\chi^E+\chi^B$ be its required mass-spinor probe and $z=\chi^E-\chi^B$ the difference of its two original clover contributions. Both are gauge invariant. For a probe $v$ let $A_v$ and $\mathfrak m_v$ be its fitted coefficients of $T_0$ and the mass column, respectively, in the original equations $s_i+A_v\tau_i+\mathfrak m_v c_i=0$. The normalization of $S_0$ and $T_0$ is fixed by that condition. In the [November mass and current calibration][qcd] both readings belong to the same history. Here the one-gluino vacuum is the same at both probes and the two histories in each determinant are integrated independently.

Fix $0<b<77/100$ and $M>0$. Let $R$ be the time separation in lattice units and take $-b/\beta\le m\le M/R^4$ within the bare mass cap. For every $R\to\infty$ satisfying
$$
 R^7\log(2+R)\log\log(3+R)=o(\beta^{1/8}),
$$
the full probe has positive determinant and
$$
 R^2 A_u\longrightarrow\frac32,\qquad
 R^4(\mathfrak m_u-m)\longrightarrow\frac{21}{2}.                   \tag{1}
$$
If instead the stronger condition $R^9\log(2+R)\log\log(3+R)=o(\beta^{1/8})$ holds, both determinants are positive and
$$
 R^2 A_z\longrightarrow\frac{35}{12},\qquad
 R^4\left(\mathfrak m_z+\frac{11}{12}m\right)
                  \longrightarrow\frac{367}{8}.                     \tag{2}
$$
Both statements are uniform in the stated mass interval. In particular the $z$ probe has a zero at a **positive** bare mass for each sufficiently large cutoff if $M>1101/22$. In that interval every zero of the $z$ fit obeys
$$
 R^4m\longrightarrow\frac{1101}{22},\qquad
 R^4\mathfrak m_u\longrightarrow\frac{666}{11}.                      \tag{3}
$$
The left number refers to the bare mass selected with $z$. The right number is the original full-probe reading evaluated at precisely that mass. The original physical RC also specifies $R=N/3$.

## One centered difference of the full interacting comparison

In both temporal spins the [unfiltered two-plane estimate](full_spatial_ward_mass.md) bounds the divided-clover error at every disjoint integer lag up to $N/2$ by $\epsilon=C_b\beta^{-1/8}$. Compare with the infinite free Wilson–Maxwell matrices at the same nonnegative bare mass or at zero on the negative side. Every polarized error entry extends holomorphically to the disk of radius $R/2$ around $R$ for $R$ in the stated ranges. On that disk it is bounded by a constant independent of $R,N,m$. Indeed positive transfer gives each projected diagonal as an integral of $e^{-tE}$ with positive transition weights. Its modulus is bounded by its value at $\operatorname{Re}t$, which is bounded by the two thermal endpoint squared norms in the original cut representations. Real and complex polarization give the mixed entries. Fixed half-slab translations preserve a disjoint disk for large $R$. The free comparison has the same bound directly from its damped pole integral.

For large $R$ take $k=\lceil12\log(2+R)\rceil$, $h=\lfloor R/(4k)\rfloor\ge2$. Interpolate an error entry at the $2k+1$ clocks $R+jh$, $-k\le j\le k$. At the two arguments $R\pm1$ the central Lagrange weight is even in the offset. For $j\ne0$ each weight has magnitude at most $2/(h|j|)$: the factorial ratio $(k!)^2/[(k+j)!(k-j)!]$ and the product $\prod_{i=1}^k(1-1/(ih)^2)$ are at most one. The centered difference of the interpolant is bounded by $C\epsilon\log(2+k)/h$. In the contour remainder, at $|w|=R/2$ measured from $R$, the ratio of node polynomials at $\pm1$ and $w$ is at most
$$
 \frac{2}{R}
 \prod_{j=1}^k\frac{(jh)^2}{(R/2)^2-(jh)^2}\le\frac{2}{R}3^{-k}.
$$
The circle length divided by its minimum distance to $\pm1$ is bounded. The centered error is consequently at most
$$
 C_b\beta^{-1/8}\log(2+R)\log\log(3+R)/R+C R^{-12}.                 \tag{4}
$$
The comparison at all these clocks holds with one and the same bare mass. This gains the power required for (1)–(2).

## The four original two-point entries

Write $V_{ij},L_{ij}$ for the temporal-gamma and scalar spin traces against rows $i,j\in\{u,z\}$, divided here by their common $4g^2$; the original quotient cancels this factor. Let $C=4b_0$ be the leading coefficient of $R^4V_{uu}$, with $b_0=9/(32\pi^2)$ in the [native pole calculation](spatial_window_ward_mass.md). For compact mass subsequences let $mR^4\to\mu$, necessarily $\mu\ge0$. Centered derivatives below hold $m$ fixed between clocks. The free matrices give the following limits, each in units of $C$:
$$
\begin{array}{c|r|r|r}
\text{entry}& j &R^j\,\text{entry}/C &R^{j+1}\partial_0^c\text{entry}/C\\ \hline
 V_{uu}&4&1&-4\\
 V_{uz}=V_{zu}&6&1/2&-3\\
 V_{zz}&8&35/64&-35/8\\
 L_{uz}=L_{zu}&7&-(\mu/3+3/2)&\mu+21/2\\
 L_{zz}=L_{uu}&9&-(\mu/5+17/4)&\mu+153/4 .
\end{array}                                                          \tag{5}
$$
The equalities between entries in this array refer to the free comparison. The corresponding asymptotic values apply to each original ordered entry to the accuracy permitted by (4). For (1) only the entries through $j=7$ and the vanishing of the scaled scalar $uu$ entry and its centered derivative at $j=7$ are needed.

For the last two rows use the exact free [four-leaf pole and the two-plane angular calculation][angular]. Let $a,b_{\rm mag},c$ denote the positive temporal-gamma electric, magnetic and mixed weights of one gluino momentum opposite to a transverse photon, with the common scalar residue removed. Then $V_{uu},V_{uz},V_{zz}$ integrate $a+b_{\rm mag}+2c,\ a-b_{\rm mag},\ a+b_{\rm mag}-2c$. The scalar cross-plane trace vanishes. The electric and magnetic scalar weights are $-xa,xb_{\rm mag}$, respectively, with $x=(1+m+\sum_i(1-\cos k_i)-\cosh E_{\rm f})/\sinh E_{\rm f}$ from the Wilson pole, where $i$ counts the three spatial axes. Thus $L_{uz}$ and $L_{zz}$ integrate $-x(a+b_{\rm mag})$ and $-x(a-b_{\rm mag})$.

At spatial momentum $k\boldsymbol n$, $k>0$, $\boldsymbol n$ unit, write $\alpha=(1+\sum_{i\ {\rm spatial\ axes}} n_i^4)/4$. In the normalization of $V_{uu}$ the leading difference weight is $\alpha k^2/4$. The angular means of $\alpha,\alpha^2$ are $2/5,17/105$. For $y=Rk>0$, $R^3 x\to\mu/y+\alpha y^3/2$. The radial average, denoted here by brackets, uses $y^3e^{-2y}dy$ divided by its integral. Consequently
$$
 \begin{aligned}
 -R^7 L_{uz}/C&\longrightarrow \tfrac12\big[\mu\langle y^{-1}\rangle+
                 (1/5)\langle y^3\rangle\big]=\mu/3+3/2,\\
 -R^9 L_{zz}/C&\longrightarrow
       \tfrac1{10}\mu\langle y\rangle
                 +\tfrac{17}{840}\langle y^5\rangle
                 =\mu/5+17/4 .
 \end{aligned}
$$
The centered difference multiplies each pole by $-\sinh(E_{\rm f}+E_{\rm g})$. In scaled units this gives $-2y$, yielding the last column of (5). The free $V_{zz}$ moment $35/64$ includes the transverse-polarization term in [the angular calculation][angular]. Its value persists on these mass subsequences. Indeed the mixed weight is $b_{\rm mag}\sinh E_{\rm g}/\sinh E_{\rm f}$; replacing the directional factor $|\sin\boldsymbol k|/\sinh E_{\rm f}=\sqrt{1-x^2}$ by one costs at most $x^2$ relative to the leading order-$k^2$ weights near zero. Here $|\sin\boldsymbol k|^2=\sum_{i\ {\rm spatial\ axes}}\sin^2 k_i$. For $mR^4$ bounded,
$$
 R^4x^2\le C_M R^{-2}(y^{-2}+y^6)
$$
in a fixed small momentum ball. The right side is integrable against $y^3e^{-c y}dy$ also with the centered multiplier bounded by $C_M(1+y)$. At $m=0$ the same replacement costs $O(k^6)$ relative to the leading weights and does not affect the $V_{zz}$ coefficient. The remaining common residue and damping converge at every $y>0$ and are dominated by the same exponential bounds. Outside the ball the photon energy is bounded away from zero. These bounds also justify the scalar radial moments including at $\mu=0$. Replacing a negative comparison mass by zero changes $\mu$ by $o(1)$ on both clock ranges.

## Solving and testing the same Ward equations

The native identities are $S_0=-\gamma_0 z$, $T_0=\gamma_0(u+z)/2$. For each probe $v$ the two original equations therefore read
$$
 \begin{aligned}
 -\partial_0^c V_{zv}
   +\tfrac12 A_v\partial_0^c(V_{uv}+V_{zv})+\mathfrak m_v L_{uv}&=0,\\
 -\partial_0^c L_{zv}
   +\tfrac12 A_v\partial_0^c(L_{uv}+L_{zv})+\mathfrak m_v V_{uv}&=0 .
 \end{aligned}                                                       \tag{6}
$$
All terms here are integrated physical rows. For $v=u$ the determinant divided by $(4g^2 C)^2$ has leading term $2 R^{-9}$. For $v=z$ its leading term is $3R^{-13}/4$. In both cases it is strictly positive eventually. For $v=u$ multiply the first row by $R^7/C$ and the second by $R^8/C$. With unknowns $R^2 A_u,R^4\mathfrak m_u$, the limiting triangular equations are $3-2R^2 A_u=o(1)$ and $-(\mu+21/2)+R^4\mathfrak m_u=o(1)$, giving (1). For $v=z$ the respective row multipliers are $R^9/C$ and $R^{10}/C$. The limiting system is
$$
 \frac{35}{8}-\frac32 R^2 A_z=o(1),\qquad
 -(\mu+153/4)+\tfrac12(\mu+21/2) R^2 A_z+
                           \tfrac12 R^4\mathfrak m_z=o(1).
$$
The limiting coefficient matrices are invertible, so convergence of their entries justifies boundedness of the rescaled unknowns and solution of both systems. Compact subsequences give mass uniformity. At zero bare mass the $z$ mass is positive; at $m=M/R^4$ with $M>1101/22$ it is negative. The finite-volume undivided rows are polynomials and their determinant has the uniform floor above, so continuity proves (3) by the intermediate value theorem.

Finally insert the fitted $u$ coefficients in (6) against $z$. The two residuals, in the displayed order, after multiplication by $R^9/C$ and $R^{10}/C$, tend to $17/8$ and $\mu/4-201/8$. This gives a signed two-source test of current mixing at equal bare data. The coefficients refer to the unmodified fine current and its stated mixing term; the limiting interacting supercurrent still requires its physical-scale construction.

## A loss of rank inside the original two-source plane

The changing direction $v=u+lR^2 z$ with real $l$ uses only the original clovers. Its determinants are homogeneous of degree two in the probe, so the same fit comes from the bounded row $R^{-2}u+l z$. Keep the stronger clock condition of (2). In the normalization of (5), the determinant at power nine and numerator at power thirteen for the first representative converge respectively to
$$
 \begin{aligned}
 (1+l/2)(2+3l/2),\qquad
 2(\mu+21/2)+2l(\mu+153/4)+l^2(1101/32-11\mu/16).
 \end{aligned}                                                       \tag{7}
$$
Here the common divisor is $(4g^2 C)^2$ for each product of integrated original traces. Indeed $R^4 V_{uv}/C\to1+l/2$, $R^5\tau_1/(4g^2 C)\to-2-3l/2$, $R^7s_1/(4g^2 C)\to3+35l/8$, $R^8s_2/(4g^2 C)\to-(\mu+21/2)-l(\mu+153/4)$, and $R^6\tau_2/(4g^2 C)\to l(\mu+21/2)/2$. The $c_1\tau_2$ term vanishes at power nine. Substitution into the native numerator $s_2\tau_1-s_1\tau_2$ gives (7). Convergence of its polynomial coefficients is uniform in $0\le mR^4\le M$; the same holds for one $l$ derivative since the degree is two at every cutoff.

At $l=-1$ the limiting determinant is $1/4$ and the fitted mass times $R^4$ tends uniformly to $-675/8-11\mu/4$. Thus even at zero bare mass the signed full spatial measurements on $u$ and on this bounded clover direction give opposite signs at the very same clocks. As $l$ runs from $-1$ to zero the determinant stays positive for sufficiently large cutoffs. The derivative of the second polynomial has endpoint values $123/16+27\mu/8$ and $153/2+2\mu$ on this interval. It is linear between them and strictly positive. Hence at each sufficiently large cutoff there is a unique simple numerator zero on this interval obtained by moving only the probe, leaving the action fixed. At the other simple determinant root tending to $-4/3$, the limiting numerator is $-119/6-17\mu/9$, so this root is a genuine pole of the fit.

There is also an actual common zero of the two original products for another probe in this family. At $l=-2$ the first polynomial has a simple zero and the second equals $45/8-19\mu/4$. Take $M>45/38$ and choose two fixed positive values of $\mu$ on either side of $45/38$. Uniform coefficient convergence gives a unique real root of the physical determinant in a fixed small neighborhood of $-2$ for each intermediate bare mass. To see continuity, the derivative of the first polynomial at $-2$ is $-1/2$, so the exact rescaled polynomial has strictly negative derivative on this neighborhood and opposite boundary signs, uniformly for large cutoffs. Its coefficients are continuous in the bare mass, and its root tends uniformly to $-2$. Along this root the true rescaled numerator takes opposite signs at the two endpoint masses. There is therefore a joint zero satisfying
$$
 l\longrightarrow-2,\qquad R^4m\longrightarrow45/38 .
$$
At that zero the first mixing reading has $R^5\tau_1/(4g^2 C)\to1$. The two columns in the original fit have rank one, and the vanishing numerator makes its right-hand side proportional to the nonzero mixing column. This gives a consistent rank-one fit in the signed theory. At the same bare mass the required probe $u$ has the positive determinant of (1).

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/E07, Issue 107, input [8f95a975][input]. Distinct OpenAI Codex AI review and contributions by transfer_review on the two spin traces, massive transverse error, thermal interpolation and the sign of each response. [Exact radial, linear-system and interpolation checks](check_two_probe_ward_calibration.py) · [Optional full pole quadrature](check_spatial_window_ward_mass.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8f95a975d267ff3ce9723e24b11acd75a40dea67
[rc]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L55-L86
