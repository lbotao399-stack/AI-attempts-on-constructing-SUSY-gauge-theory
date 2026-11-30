# A chain of Wilson bonds gives an all-period stiffness coefficient above one half

Issue 149, Wilson–Majorana B08/C14. Li Botao, human operator. Calculation by OpenAI Codex at `3c7e35a59e64faa73f15e3a25c6f32e8498aab3f`. For the [unconditional four-dimensional angular forest and the spatial flag](angular_axis_forest.md), respectively, the following coefficients have strict probability margins:
$$
 u=\frac{1251}{2500}>\frac12,\qquad u_{\rm spatial}=\frac{2677}{10000}.
$$
In particular at the negative running mass $m=-12/(25\beta)$ on every spatial period, the top even and odd physical transfer eigenvalues satisfy
$$
 \liminf_{N\to\infty}\beta\log(\Lambda_+/\Lambda_-)
 \ \ge\ \frac{1251}{2500}-\frac{12}{25}=\frac{51}{2500}.
$$
At $t=N/3$ on every $3\mid N$ and fixed $K>0$, $\beta=4\log N/K$, the upper rates of $(\beta/N)\log[(|P|+|\widehat\delta|)/Z_N^2]$ at the negative and positive running masses are $-17/1250$ and $-817/1250$, respectively. The same upper bounds hold for $(\beta/N)\log\|\mathcal W(t)\|$ with the original [two-plane Wronskian](physical_ward_secants.md). The physical signs of $P$ and $\widehat\delta$ still require their relative electric and magnetic weights.

## The marginal angular law of adjacent parallel bonds

Keep the forced auxiliary Wilson law of the [weighted-axis proof](angular_axis_forest.md). Fix the exterior of $k\le32$ parallel light bonds on successive slices of its heavy angular axis, with all auxiliary angular directions held fixed. Consecutive bonds appear together in one elementary plaquette; no other plaquette contains two of them. Using left and right Haar translations at the two ends of each bond, successively remove the two fixed side links of every shared plaquette. There is no consistency condition around a cycle on this open chain. In these coordinates the shared Wilson term is the real quaternion scalar product $q_i\cdot q_{i+1}=\operatorname{Re}(q_i q_{i+1}^*)$ for unit quaternions $q_i$. All unshared plaquettes contribute linear real quaternion forms, one for each incidence. Fixed left and right changes only rotate the two target sphere directions of each test. The remaining positive forced density has logarithm uniformly Lipschitz under changes of each individual quaternion by [the single-bond heat estimate][forced].

After the first $j-1$ bonds have been integrated without any remaining test, condition on all bonds after $j$. In the resulting $j$-bond integral the two end quaternions each have five unshared plaquettes, every interior quaternion four. For $j=1$ there are six. This count includes the shared plaquette with a fixed neighbor when present. Take one-parameter left rotations
$$
 q_i(\theta)=\exp(a_i\theta X/2)q_i(0),\qquad a_j=1 ,
$$
where $X$ is an imaginary unit quaternion. This rotates the last adjoint output through angle $\theta$ about $X$. An unshared linear unit-staple term has second derivative bounded below by $-a_i^2/4$. A shared scalar product is the real part of $\exp[(a_i-a_{i+1})\theta X/2]q_i(0)q_{i+1}(0)^*$ by cyclicity of the real trace, hence has second derivative bounded below by $-(a_i-a_{i+1})^2/4$. Thus the second derivative of the complete Wilson log weight is bounded below by $-\beta/4$ times
$$
 6\sum_{i\;\mathrm{chain\ sites}}a_i^2
      -2\sum_{i,i+1\;\mathrm{neighbors}} a_i a_{i+1}.
$$
Minimize over $a_1,\ldots,a_{j-1}$. Completing the squares successively gives
$$
 C_1=6,\qquad C_i=6-1/C_{i-1},\qquad
 \sum_{i<j\;\mathrm{chain\ sites}} C_i(a_i-a_{i+1}/C_i)^2+C_j a_j^2 .
$$
The minimizing coefficients $a_i=a_{i+1}/C_i$ belong to $(0,1]$, and the resulting curvature bound is $-\beta C_j/4$ at every configuration and every angle.

Let the terminal adjoint output start at its prescribed target direction. Integrate $q_j(0)$ over the Haar stabilizer fiber of that target and the other $j-1$ quaternions over full Haar measure. Average also over the uniform unit axes $X$ in the plane perpendicular to the target. At fixed $0<\theta<\pi$ this maps the last quaternion to the Haar fiber over the sphere circle of polar angle $\theta$, with uniform azimuth; the other $j-1$ rotated quaternions still have full Haar measure. Consequently the original radial integration has factor $\sin\theta\,d\theta$ times the resulting average of its density.

First freeze the positive non-Wilson factor at the initial quaternions and denote this radial average by $J(\theta)$. It is even by $X\mapsto-X$. For each fixed integration tuple the log of the Wilson weight plus $\beta C_j\theta^2/8$ is convex by the curvature bound. Hölder's inequality preserves logarithmic convexity after positive averaging, including the frozen initial factor. Hence $J(\theta)e^{\beta C_j\theta^2/8}$ is even and nondecreasing for positive $\theta$. The actual radial average differs from $J(\theta)$ by a factor between $e^{-Cj\theta}$ and $e^{Cj\theta}$ because the non-Wilson logarithm is uniformly Lipschitz on each link.

The angular test is $\exp[-4\lambda\beta\sin^2(\theta/2)]$, where $\lambda>0$ is the fixed light tilt. On $\theta\ge\beta^{-1/3}$ this test is at most $\exp[-4\lambda\beta^{1/3}/\pi^2]$. On the smaller interval the effect of unfreezing the density in its conditional mean is at most $e^{2Cj\beta^{-1/3}}$. Under $J(\theta)\sin\theta\,d\theta$ restricted to that interval the mean of the decreasing test is no larger than under $e^{-\beta C_j\theta^2/8}\sin\theta\,d\theta$ there. Indeed the change of density is nondecreasing, so its covariance with the test is nonpositive by integrating their differences against two independent copies. Setting $z=\sqrt\beta\theta$ in the reference integral and using $\sin\theta\le\theta$ for domination gives the bound on the original single test after marginalization:
$$
 \frac{\int_0^\infty z e^{-(C_j/8+\lambda)z^2}\,dz}
      {\int_0^\infty z e^{-C_j z^2/8}\,dz}+o(1)
 =\frac{C_j}{C_j+8\lambda}+o(1).                                    \tag{1}
$$
All errors are uniform in the exterior links, test directions and $1\le j\le32$. This proof also covers vanishing external staples. Integrate the product of tests starting at the first end. Bound its current test by conditional expectation with all later bonds fixed, then integrate the next test in the marginal of the *same* law. The chain costs at most the product of the $k$ factors (1).

## Restoring the angular forest and the original mass

On the high set $S$ of the [weighted-axis calculation](angular_axis_forest.md), choose the least-mismatch axis for the heavy weight, with the same finite union over possible choices as there. For a fixed other axis, its light bonds form parallel chains on successive heavy slices. The number of nonempty runs is $O(v/L+|\partial S|)$: a first edge starts at the rectangle face or follows a missing edge whose endpoint is separated by a heavy cut edge from its successor in $S$. Split each run into chains of length 32. Fewer than 32 light bonds per run remain, costing $o(v)$ since $L\to\infty$ and $|\partial S|=O_\delta(v/\sqrt\beta)$. Drop their tests, each bounded by one. This construction partitions the light edges for every light axis, with no overlap. For each full chain condition on its complement in the original law, apply the product bound just proved, and iterate. The heavy-line angular integration and its tangent entropy (2) are unchanged. For $p=3$ the chain direction and the bond orientation are both spatial, allowing the temporal links to have any prescribed values.

Use the integer weights and return counts $R_{2l}$, degree $D$ and weight ratio $r$ of (2) there. The bad-box rate is strictly negative whenever
$$
 2\lambda u\frac{r+p-1}{p}+\log(D/w_1)
 -\sum_{\substack{1\le l\le16\\\mathrm{walk\ orders}}}
           \frac{R_{2l}}{2lD^{2l}}
 -\frac{p-1}{32}\sum_{\substack{1\le j\le32\\\mathrm{chain\ bonds}}}
           \log(1+8\lambda/C_j)<0 .                                  \tag{2}
$$
At weights $(7,5,5,5)$, $\lambda=41/20$, $u=1251/2500$ and at weights $(13,10,10)$, $\lambda=27/10$, $u=2677/10000$, the [exact rational bound](check_angular_chains.py) gives (2) less than $-1/5000$. The covariant heat and bordered-determinant restoration uses this strict margin unchanged at each fixed $b<u$. The angular construction and local bounds apply also on the spatial $N^3$, temporal $n=N^6$ rectangle, where its polynomially many boxes still cost $e^{-c\beta^2}$ in total. The [two-closure winding proof (1)](signed_winding.md) then gives the asserted odd/even spectral gap after subtraction of $\log(1+m)$ and multiplication by $\beta$. On the cube the original rows, their two independent products, and the Wronskian use the [three-cut angular proof](all_period_angular_ward.md), giving the stated upper rates. All source clovers retain their original normalization.

[forced]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forest_mass_window.md
