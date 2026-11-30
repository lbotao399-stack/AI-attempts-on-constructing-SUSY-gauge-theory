# A stiffness coefficient of 61/100 on every physical period

Issue 149, Wilson–Majorana B08/C14. Li Botao, human operator. Calculation by OpenAI Codex at `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. On all the cubic periods and masses of the [all-period Ward proof](all_period_angular_ward.md), its four-dimensional angular coefficient can be taken as $u=61/100$. The [common spatial bound](../reviews/conditional_angular_forest.md), with arbitrary prescribed temporal links, admits $u_{\rm spatial}=149/500$. At the two original running masses $m=\mp12/(25\beta)$ in the order negative, positive, this yields
$$
 \liminf_N\beta\log(\Lambda_+/\Lambda_-)\ge
 \frac{13}{100},\quad\frac{109}{100},\qquad
 \limsup_N\frac\beta N\log\frac{|P(N/3)|+|\widehat\delta(N/3)|}{Z_N^2}
 \le-\frac{13}{150},\quad-\frac{109}{150},                          \tag{1}
$$
respectively. Here $\Lambda_+,\Lambda_-$ are the top even and odd physical transfer eigenvalues and $\beta=4\log N/K$ at fixed $K>0$. The Ward row products have their original two independent vacuum factors. The first inequalities apply on every spatial period; the second apply on $3\mid N$. These angular bounds on the positive side also admit the stronger [all-spatial nonnegative-mass ground estimate](all_spatial_periods_gap.md).

## Conditional integration at the two endpoints of a light link

Choose the least-mismatch heavy axis as in the [weighted angular forest](angular_axis_forest.md). On its high-site set the light axes are the other $p-1$ angular directions, with $p=4$ for the full integral or $p=3$ for the spatial flag. Fix an order of these light axes. Delete tests on links within a fixed two-site layer of the rectangle boundary, except for the heavy lines; this loses only $O(v/L)$ light factors on a target rectangle of volume $v$ and side scale $L$. Within a light orientation $\mu$, order its positive bonds by increasing sum of the three transverse lattice coordinates, breaking ties by increasing $\mu$ coordinate and then any remaining coordinates. All these coordinates are in the open rectangle.

At a positive target link $Q$ from $x$ to $y=x+\hat\mu$, suppose $j$ light orientations have already been integrated. A link whose test has been removed is still integrated in the same full measure. To bound the target factor condition on the links outside the following finite set:

* the target, both signs of the $j$ previous perpendicular orientations incident to each of $x,y$, and the backward collinear bond at $x$;
* the three positive bonds parallel to $Q$ based at $x-\hat\nu$ for the three axes $\nu\ne\mu$ of the four-dimensional lattice.

Each nontarget link in this set either had no factor, or its test preceded the current one. In the second bullet the transverse sum is one smaller; on the backward collinear bond the transverse sum is the same and the longitudinal coordinate one smaller. When $p=3$ even the parallel helper displaced in time is a spatial bond: no temporal link is varied. All later light tests and every heavy factor are fixed in this conditional integral. If a helper carried a discarded boundary test, its variable is still available. The retained targets and their helper links lie inside the forced box.

Identify $SU(2)$ with the unit quaternions. Start $Q$ in the stabilizer fiber for which its adjoint output equals its prescribed sphere target and let $X$ be an imaginary unit quaternion perpendicular to that target. Rotate $Q$ to $e^{\theta X/2}Q$. Write $Y=Q^*XQ$ for the same generator at the other endpoint. It is constant along the rotation of $Q$. For each signed perpendicular direction $s$ let $A_s$ and $B_s$ be the respective outward side links at $x$ and $y$ (use the inverse stored link for a negative direction). Set $a_s=a$ when this orientation is among the $j$ preceding ones, and $a_s=0$ otherwise. Make the simultaneous changes
$$
 A_s\mapsto e^{a_s\theta X/2}A_s,\qquad
 B_s\mapsto e^{-a_s\theta Y/2}B_s .
$$
Rotate the backward collinear outward link of $x$ by left multiplication with $e^{(ja/3)\theta X/2}$. The forward collinear outward link at $y$ stays fixed. For each negative perpendicular $s$ rotate the parallel helper at $x+s$ by left multiplication with $e^{c_s\theta A_s^*XA_s/2}$, $c_s=(1-2a_s)/6$. For positive $s$ set $c_s=0$. The conjugated generator $A_s^* X A_s$ is constant on the side-link rotation. For fixed $\theta,X$ this transformation of the helper integrations preserves product Haar: first fix the target, then the side links, and integrate the parallel helpers by left translation; the side links then use Haar translations at the two endpoints. The same conditional change takes the full target stabilizer Haar fiber onto the rotated target fiber.

## Elementary Wilson curvatures

The plaquette across $Q$ in direction $s$ has scalar part $\operatorname{Re}(Q B_s Q_s^* A_s^*)$, with $Q_s$ the parallel link across that square. Under these changes the scalar part becomes
$$
 \operatorname{Re}\left(e^{(1-2a_s-c_s)\theta X/2}Q B_s Q_s^* A_s^*\right).
$$
This uses $Qe^{-a_s\theta Y/2}=e^{-a_s\theta X/2}Q$ and cyclicity of the real trace. Its second derivative is at least $-(1-2a_s-c_s)^2/4$. Each of the other five squares of a parallel helper contains no other rotated link, and contributes at most $c_s^2$ to the corresponding four-times-curvature loss. Thus the six target squares, together with these additional helper squares, cost
$$
 \sum_{s\;\mathrm{perpendicular\ signed\ axes}}
       [(1-2a_s-c_s)^2+5c_s^2]
 =\frac{11}{6}\,[j(1-2a)^2+3-j].
$$
Every other varying square meets exactly one endpoint star. For two different nonopposite arms there it costs the square of their speed difference because the arms rotate about the same generator at that endpoint. The two endpoints have $n=2j$ occupied perpendicular arms apiece. Their perpendicular-to-perpendicular cost is $2n(6-n)a^2$: both signs of each occupied orientation are present, so every occupied–empty pair is perpendicular. The collinear-arm costs at $x$ and $y$ are respectively $n(a-na/6)^2+(6-n)(na/6)^2$ and $na^2$. These enumerate all squares: any plaquette through a helper parallel to $Q$ which touches another rotated bond must be its target square, and any plaquette through both endpoint stars crosses $Q$.

The total Wilson log Hessian along this perturbation is bounded below by $-\beta C_j/4$ with the following three exact choices:
$$
 \begin{array}{c|ccc}
  j&0&1&2\\\hline
  a&0&11/80&11/54\\
  C_j&11/2&1199/240&649/162 .
 \end{array}                                                         \tag{2}
$$
The positive forced Pfaffian remains uniformly log-Lipschitz when these finitely many internal links vary. The speed of every link is bounded independently of the field. Freeze this factor on the initial fiber and integrate the rotated Wilson weights over this fiber, the other Haar links and the azimuth of $X$. As in the [chain proof (1)](angular_wilson_chains.md#the-marginal-angular-law-of-adjacent-parallel-bonds), multiplying the radial average by $e^{\beta C_j\theta^2/8}$ gives an even logarithmically convex function. On $0\le\theta\le\beta^{-1/3}$ restoring the initial factor to its true value costs $e^{O(\beta^{-1/3})}$ in the mean; outside, the test itself is bounded by $e^{-4\lambda\beta^{1/3}/\pi^2}$. Comparing decreasing radial functions with the Gaussian reference gives the uniform conditional upper bound $C_j/(C_j+8\lambda)+o(1)$ on the current test, including arbitrary target directions. Integrate against all later tests, which are measurable on the exterior of this helper set, and iterate in the specified order.

## Probability exponent and physical normalization

For each light orientation there are $v-O(\alpha v+v/L)$ factors before the boundary removal, where $\alpha$ bounds the proportion of missing high sites. Use the original weighted tangent determinant, heavy-line integration and flat returning walk weights $R_{2l}$ from [the axis proof (1)–(3)](angular_axis_forest.md). At integer axis weights $(w_1,w_2,\ldots,w_2)$, ratio $r=w_1/w_2$, and degree $D=2\sum_{i\;\mathrm{axes}}w_i$, the limiting forced exponent is bounded arbitrarily close from above by
$$
  2\lambda u\frac{r+p-1}{p}+\log(D/w_1)
  -\sum_{\substack{1\le l\le16\\\mathrm{walk\ orders}}}
      \frac{R_{2l}}{2lD^{2l}}
  -\sum_{\substack{0\le j\le p-2\\\mathrm{preceding\ orientations}}}
      \log(1+8\lambda/C_j).
$$
For $p=4$ use $(7,5,5,5)$ and $\lambda=49/30$; for $p=3$ use $(13,10,10)$ and $\lambda=12/5$. For the two stated thresholds this expression is strictly less than $-1/2000$. The [rational replay](check_ward_link_stars.py) computes the sixteen weighted return counts, bounds the combined logarithm below by 36 positive rational terms and verifies (2). It also enumerates all varied plaquettes of the three local configurations and checks their exact second derivatives at noncommuting rational unit quaternions.

Fix any strict mass margin $b<u$. The resulting $e^{-c v}$ bound on each forced box allows all original adaptive mass corrections to be restored on both the cube and the polynomially long temporal rectangle as in the [signed temporal decay](signed_temporal_decay.md) and [spin-closure comparison](signed_winding.md). At $m=\mp12/(25\beta)$ one has $\beta\log(1+m)\to\mp12/25$. The ground and two-row exponents are therefore $u\mp12/25$ and $-2(u\mp12/25)/3$, proving (1). The same two-product rates apply to the norm of the [physical Wronskian](physical_ward_secants.md) at that cut. The fit of the physical mass requires the signed secants inside those absolute bounds.
