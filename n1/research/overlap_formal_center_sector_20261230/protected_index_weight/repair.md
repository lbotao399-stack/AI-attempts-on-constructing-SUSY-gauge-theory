# A protected integral estimate with all placements counted

Use [README](README.md) and [determinant](determinant.md) (D1)–(D10).
Write $X$ for an integration field, $Y$ for a minimal comparison,
$V=N^4$, $m=|S|$ for the number of variable edges.
Keep $\beta/\log N$ in a compact subinterval of $(0,\infty)$
and put $b_0=\liminf\beta/\log N$. No comparison uses an
independent law on a chosen exterior.

Fix $\chi=\pm1$ and a minimal sign $\tau$ ($\tau=\chi$ at $h=0$).
Use the **single** directional factor $\mathcal P_{S,\chi}$ of
(D1), even on the sign-changing branch. Put
$$
 q=|\chi r-\tau h|/2,\quad
 f=\mathbf1_{\{h=1,\ \chi=-\tau\}},\quad
 g_S(X)=
 \begin{cases}
 1& f=0,\\
 \tfrac12\operatorname{Tr}K_S^2\Pi_X& f=1 ,
 \end{cases}
 \qquad r=h+2 .
$$
Thus $q=1+f$. The product $g_S c_h$ vanishes at extra
kernel pairs. For any $\theta\ge0$, $\epsilon_N\downarrow0$,
$\eta_N\downarrow0$ call a mask exterior eligible if there exists
a completion $Y$ satisfying
$$
 \nu(Y)=2\tau h,\quad c_h(Y)>0,\quad
 E_{\mathcal R(S)}(Y)\le\eta_N,\quad
 \log\mathcal P_{S,\chi}(Y)\le(\theta+\epsilon_N)\log N .          \tag{R1}
$$
Require the closed corrected collar. Exterior faces of zero
weight contribute nothing. The existence event is measurable
by compact projection, first requiring $c_h\ge1/k$ and then
taking a countable union. The matrices, kernels and singular
costs are continuous on those compact sets at fixed index.

Let $\mathcal U$ be the union over the indicated masks of the
protected fillings $\nu(X)=2\chi r$ of eligible exteriors.
There is **no** inverse or regularity test on the protected field.
Then
$$
 \boxed{\displaystyle
 \limsup_{N\to\infty}
 \frac{\log\left[\lambda^r Z_\chi(\mathcal U)/z_h\right]}{\log N}
 \ \le\ 4(1-f)-r+\theta+\xi-\frac{48\pi^2}{25}b_0 q .}             \tag{R2}
$$
Use $\log0=-\infty$ and either of the following.

* All connected sets of at most
  $\alpha\log N/\log\log N$ links, with adjacency by sharing a
  vertex or plaquette. Here $\xi=3\alpha/8$.
* A family of translated shapes with $m\le m_N=o(\beta)$,
  at most $e^{o(\beta)}$ shapes before translation, admitting
  the exact Haar integration of §3 below. Here $\xi=0$.
  This includes all interior Dirichlet boxes of that size.

Conditional on the original fitted slope $b_0=3/\pi^2$ the limits for
$(h,f)=(0,0),(1,0),(1,1)$ are respectively at most
$$
      \theta+\xi-94/25,\qquad \theta+\xi-119/25,\qquad
      \theta+\xi-363/25 .                                         \tag{R3}
$$
These are bounds on the **scaled** insertion, including $\lambda^r$.
For example the first still gives decay at $\theta=0$ for
$\alpha<752/75$. On any restriction also requiring affected
protected chords $\le\delta_N\to0$, the energy coefficient
$48\pi^2/25$ in (R2) improves to $2\pi^2$ by (G2). With only the
earlier action estimate one can replace it by $9\pi^2/5$ throughout.
The exact power $\theta$ allows a polynomial determinant loss.
For instance a fixed number $k$ of singular directions of
$D_Y^+ M_\chi K_S$ of size at most $N^\gamma$ for $\gamma\ge0$ and a bounded
operator norm after them cost at most
$k\gamma\log N+O_k(m+1)$ in log by (D1). The rest of the
spectrum may approach zero elsewhere.

The estimates adapt the gauge integrations of
A/irregular_charged_masks §3 and A/dirichlet_box_charged_comparison
to the protected coefficient itself. The new determinant estimates,
longer holomorphic radius, charged denominator and kernel-weighted
placement sum are needed. Neither the earlier thermal terminal
coefficient nor a global lower gap is substituted here.

## 1. Denominator with only a polynomial local determinant cost

Fix one eligible exterior and any witness $Y$ in (R1).
Let $\mathcal P$ consist of all faces meeting $S$, counting also
faces meeting only the gauge-fixed links of $S$. Use $d_S=m$ independent variables unless quotienting in §3.
To obtain the denominator, vary the free links by right factors
$\exp(X_e)$, integrating over independent real three-dimensional
Lie balls of radius $\beta^{-1/2}$, with all other varying
directions taken as zero. The Haar Jacobian is bounded below by
$c^{d_S}$ in these coordinates. Every face containing a changed
edge is in the strict positive collar eventually since its original
chord is at most $\sqrt{2\eta_N}$. Thus along the real contraction
by $0\le t\le1$ the index stays $2\tau h$.

For each choice of logarithms use (D7) for $f=0$ or (D10) for
$f=1$. This gives a holomorphic function $p$ on a disk of radius
$R=c\sqrt\beta$ with $p(0)=1$ and
$$
 \log\sup_{|z|\le R}|p(z)|\le L=O_\theta(\log N),\qquad
 |p(t)|=\frac{g_S(Y(t))c_h(Y(t))}{g_S(Y)c_h(Y)} .
$$
The implied constant is independent of the kernel mass on the
changed links. The same radius works simultaneously for all
logarithms in the product ball. $Y(t)$ denotes the field with
those logs multiplied by $t$.

Here is the quantitative real-ray step. For $R$ sufficiently large,
Jensen on the radius $R$ bounds the number of zeros within
$2\sqrt R$ by $C L/\log R$. On a zero-free circle of radius
$D\in[\sqrt R,2\sqrt R]$ remove the interior zeros $\zeta$ with
Blaschke factors $D(z-\zeta)/(D^2-\bar\zeta z)$.
For the quotient $p_*$, $L-\log|p_*|$ is nonnegative harmonic
and its value at zero is at most $L$. Hence
$\log|p_*(t)|-\log|p_*(0)|\ge-CL/D$ on $[0,1]$ by Harnack.
For each removed factor the ratio to its value at zero has
modulus at least
$|1-t/\zeta|/(1+1/D)$. For $|\zeta|\ge2$ this costs a
bounded negative log. Otherwise integrate
$\log|t-\Re\zeta|-\log 2$ over $[1/2,1]$ with the uniform law.
Its infimum over $\Re\zeta$ is finite. Consequently
$$
 2\int_{1/2}^1 |p(t)|\,dt
    \ge\exp[-C L/\log R] = \exp[-o(\log N)] .                       \tag{R4}
$$
The last step uses Jensen for the real exponential and the
integrability of logarithmic zeros. Normalizing the factors
at zero before taking this average is essential for the gain.

Integrate (R4) over the original logarithm balls. For each $t$
the contracted domain is contained in the initial one and
the inverse Jacobian is at most $2^{3d_S}$. Thus in conditional
Haar units the integral of $g_S c_h$ on the balls is at least
$$
        \beta^{-3d_S/2}\,e^{-Cm-o(\log N)}\,g_S(Y)c_h(Y).
$$
The case of zero free directions follows directly. On these
balls the sum of deficits over faces containing a variable
link, denoted by $E_{\mathcal P}$, increases from $E_*$ at $Y$
by at most $C\sqrt{m\eta_N/\beta}+Cm/\beta$. Use the chord
triangle inequality and Cauchy–Schwarz with at most $6m$ faces.
The affected convolution weights have a uniform positive lower
bound. Dropping the common exterior factors and the common
$e^\beta$ on each such face, the conditional integral of
$g_S c_h$ is at least
$$
  \beta^{-3d_S/2}
  e^{-\beta E_*-Cm-C\sqrt{\beta m\eta_N}-o(\log N)}
  g_S(Y)c_h(Y).                                                    \tag{R5}
$$
No inverse of the coarse or fine measure was taken at extra
zero modes. The normalization in (R4) was only at the one
strictly positive reference quantity.

## 2. Numerator and the count of free face variables

Write $A_0=48\pi^2/25$. By (G2) a protected filling has
$E_{\mathcal P}\ge E_*+A_0q-2\eta_N$. By (D2) its $H_r$ is at
most $C g_S(Y)c_h(Y) N^{\theta+\epsilon_N}$.
The statement extends to $s_X>r$ by zero. The convolution
weights have a fixed upper bound. Suppose the conditional
Haar integral admits a bound
$$
              \int e^{-u E_{\mathcal P}}\,dX_S
                     \le(Cu^{-3/2})^b,\qquad 1\le u\le\beta .      \tag{R6}
$$
Use $\beta-u$ on the index energy gap and $u$ on (R6).
Upon dividing by (R5), the log quotient of the protected
integral by the weighted minimal integral is at most
$$
 \begin{aligned}
   -(\beta-u)(A_0 q-2\eta_N)+u\eta_N
   &+\tfrac32(d_S-b)\log\beta+\tfrac32 b\log(\beta/u)\\
   &+\theta\log N+Cm+C\sqrt{\beta m\eta_N}+o(\log N).
 \end{aligned}                                                     \tag{R7}
$$
We used $E_*\le\eta_N$. This bound holds for **every** eligible
exterior independently of the chosen witness. The weighted
denominator is an integral over all its completions.

For arbitrary masks in the first family take the least represented
axis, condition on its parallel links and sweep the remaining
orientations along that axis. For each transverse orientation on
each line at least one transverse link is prescribed, since $m<N$.
In each run after a prescribed link replace the current transverse
link by the immediately preceding mixed face. The adjacent parallel
links and previous transverse link are known. Inversion,
translation and the plaquette sign preserve Haar. All these
faces are distinct. The class density $2\sin^2\vartheta/\pi$ and
$1-\cos\vartheta\ge2\vartheta^2/\pi^2$ give (R6) with
$b\ge3m/4$. Choosing $u=\beta/\log\beta$ gives
$\tfrac32 b\log(\beta/u)=o(\log N)$ and at most
$(3\alpha/8+o(1))\log N$ from the preceding term.
All other error terms in (R7) are $o(\log N)$.

## 3. Boxes and the endpoint integral

More generally suppose one can use a site gauge preserving
all fixed links to set a forest of variables equal to the
witness values, with exact product Haar on $d_S$ remaining
variables for invariant functions. Suppose also that distinct
affected faces replace these variables successively by conditional
Haar translations and inversions. This is the shape condition
in the second family. It gives $b=d_S$. The weights $g_S,c_h,H_r$,
the eligibility test and the clipped link energies are all
invariant under the internal rotations. $K_S$ commutes with them.

For interior Dirichlet box edges of $[0,l]^4$, $2\le l<N-1$,
fix the first $l-1$ links on every interior temporal column by
successive interior site rotations from the lower boundary.
Conditional on those links the other variables undergo fixed
translations at their endpoints. There are
$d_S=(3l+1)(l-1)^3$ free links. Sweep transverse links from below
as in §2. For the remaining top temporal links use mixed faces
immediately preceding their columns in the first transverse
axis, starting from the fixed boundary links. The upper transverse
links and their lower neighbors are now known. This is the
integration of A/dirichlet_box_charged_comparison, unaffected by
central signs on faces. It has no fermionic time reflection.
Choose $u=\max(1,m)$ in (R7). Then $u=o(\beta)$ and
$m\log(\beta/m)=o(\beta)$ uniformly for $m\le m_N=o(\beta)$.
The entropy term on these masks is therefore $o(\log N)$.

Finally integrate the fiber inequalities over exteriors, then sum
over masks. For the first family the bounded-degree walk count
gives $\le C^{m+1}$ shapes up to translation. For either family
the number of shapes including sizes is $e^{o(\log N)}$.
The denominator on every fiber was weighted by the **endpoint**
$g_S$. At $f=0$ each shape has at most $V$ translates. At $f=1$,
for each minimal field $X$ and a given shape,
$$
 \sum_{\rm translates}g_S(X)
 \le \tfrac12\operatorname{Tr}\!\left(\Pi_X\sum_S K_S^2\right)
 \le C m ,
$$
since $\Pi_X$ has complex rank two, and at any site the sum is
bounded by summing an exponential from each of the $2m$ endpoints
over all translations. Extra-kernel fields cost zero after
multiplication by $c_h$. This pays for the whole location count
on the odd opposite-sign branch, including overlaps. Merely
summing the reference weights at different exteriors would not
justify this gain. Since $\log\lambda/\log N\to-1$, (R7) now
gives (R2).

The result controls a union in the original measure. It does
not assert that union is typical. [Diffuse obstructions](diffuse.md)
give a lower bound on what such local comparisons can leave out.
