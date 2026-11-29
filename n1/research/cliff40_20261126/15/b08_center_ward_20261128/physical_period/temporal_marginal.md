# Signed temporal marginal at small negative running mass

Issue 149, Wilson–Majorana B08.3, input `f9217440b372fd8491032c0b62f4203ef662f6ef`. Li Botao, human operator. OpenAI Codex, calculation. The original four-dimensional lattice has side $N$, periodic fundamental links and an antiperiodic temporal gluino. Write $T$ for an arbitrary assignment of **all** temporal links. At fixed $T$ integrate the spatial links with product probability Haar measure and the original Wilson weight $e^{-\beta E}$. The integrals with the oriented vacuum Pfaffian, its modulus, and the comass of the unnormalized $2k$-gluino tensor are denoted by $Z_m(T)$, $Z_{\rm abs}(T)$ and $Z_{F_k}(T)$ respectively. The comass is the supremum over $2k$ unit insertion rows, including singular-field saturation.

Suppose $\beta/\log N$ tends to a strictly positive finite limit. In particular this includes $\beta=4\log N$ and the fixed-physical-period bare Wilson stiffness recovered from the October submission, where that limit is $11/(3\pi^2)$. Here the Majorana factor belongs to the Wilson–Majorana extension. [October running law and action conversion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/selected_lattice_curvature.md)

Use the comass one-link density bound $D=18\beta+24$, and put $a=\sqrt{32/27}$ in this proof. For each $p>0$ there are constants $C,c>0$ such that for sufficiently large $N$ and the full interval

$$
 -\frac{a}{48D}+C D^{-7/6}\le m\le0
$$

one has $Z_m(T)>0$ for **every** $T$. There is a set of spatial fields, independent of $T,m,k$, of probability at least $1-N^{-p}$ in each conditional absolute vacuum and comass law. On that same set $\operatorname{Re}D_m\ge h I$ for every $T$, with $h\ge cD^{-7/6}$. Consequently

$$
 1\le\frac{Z_{\rm abs}(T)}{Z_m(T)}\le(1-2N^{-p})^{-1},\qquad
 \frac{Z_{F_k}(T)}{Z_m(T)}
 \le \frac{h^{-k}}{(1-N^{-p})(1-2N^{-p})}.
$$

For any fixed $0\le b<a/864$, the interval $-b/\beta\le m\le0$ admits $h\ge c_b/\beta$ and the same estimates with $N^{-p}$ replaced by $e^{-c_b'\beta^2}$. Bounds are uniform over all allowed $k$. The complete signed measure after spatial integration therefore has a strictly positive density on the entire temporal field space. In either range any positive reweighting depending only on $T$ preserves the stated ratios after integration, provided its total integral is finite and nonzero.

## Conditional input

At an interior vertex $x$ of a rectangular box let $s_x$ be the smallest singular value of the vertical stack of $I-\operatorname{Ad}U_p$ for its three forward **spatial** plaquettes. Each plaquette has a private spatial link, so all temporal links may be specified in advance. The one-link density for the rotated direction of a unit color vector is bounded by $D$ under an absolute source comass, uniformly in the remaining links. Choosing the maximal-angle plaquette and bounding the two other squared chord distances by the triangle of total squared chord $3s_x^2$, the source proof gives
$\Pr(Ds_x^2\le t\mid\text{exterior})\le(27/32)t^2$. Both estimates hold under the original absolute Pfaffian by taking $k=0$. Integrating this bound from $0$ to $a$ gives conditional mean at least $2a/3$ for $Y_x=\min(a,Ds_x^2)$. [Comass one-link bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/planar_wilson_link_density.md) · [Three spatial plaquette bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/joint_spatial_plaquette_caps.md)

Choose $0<z<a/12$, $d=(2a/3-4z)/(32D)$, and $L=\lfloor z/(8a\sqrt d)\rfloor$. Partition each of the four coordinate axes into intervals of lengths between $L$ and $2L$ and delete the edges between the resulting boxes. In a box of volume $v$ extend $Y$ by zero on the three upper spatial faces. Mark the box bad if its mean over all $v$ sites is at most $2a/3-3z$. These marks use only the spatial links.

If the internal covariant half-Laplacian has a normalized mode of energy at most $d$ for some temporal assignment, its pointwise norm $f_x$ satisfies $\sum_x(f_x-\bar f)^2\le2L^2d$. This uses $|f_x-f_y|\le |\psi_x-U_{xy}\psi_y|$ also on every temporal edge and the first nonzero scalar path eigenvalue $4\sin^2(\pi/(2n))\ge4/n^2$ for each side length $n\le2L$. Hence $\|f-v^{-1/2}\|_2\le2L\sqrt d$ and $\sum_x|f_x^2-v^{-1}|\le4L\sqrt d$. Telescoping each of the three forward spatial plaquettes costs four squared differences. Each spatial edge occurs at most four times, so $\sum_x s_x^2 f_x^2\le32d$ on the tested vertices. These bounds imply

$$
 \frac1v\sum_{x\ \mathrm{box\ sites}}Y_x
 \le 32Dd+4aL\sqrt d\le 2a/3-3z.
$$

Thus on the complement of the bad boxes every choice of temporal links has $\operatorname{Re}D_0\ge dI$, after adding back the positive crossing energies. This extends the scalar profile estimate of the spatial Neumann argument along time while the flag remains measurable from spatial plaquettes. [Scalar profile estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/mean_spatial_plaquette_gap.md)

## Probability and signed division

For $1/L=o(z)$, omission of the upper spatial faces, a fraction at most $3/L$, shows that a bad box has interior mean at most $2a/3-2z$ for all sufficiently large $N$. Use the eight spatial coordinate parity classes. At different times their spatial links are disjoint, and on any one time slice the forward cubes of different roots in a class have disjoint edges. Each class has at least $v/16$ tested sites eventually. For a class of $q$ sites the tower property and the conditional bounded-variable inequality give

$$
 \mathbb E\exp\!\left(\lambda\sum_{x\ \mathrm{class}}(2a/3-Y_x)\right)
 \le \exp(q\lambda^2 a^2/8)\quad(\lambda\ge0).
$$

This bound holds conditional on all temporal links; it needs no independence among the physical sites. Taking $\lambda=8z/a^2$ bounds a downward deviation of $2z$ by $\exp(-8qz^2/a^2)$. Including all boxes and classes gives exceptional probability at most $8N^4\exp[-L^4 z^2/(2a^2)]$. The conditional comass denominators exist for every $T$: the spatially homogeneous Hurwitz fixture has a gap $1/8$ for every $T$, and on a spatial neighborhood its vacuum and each comass are strictly positive throughout the stated mass interval. [Deterministic spatial gap and fixture](spatial_gap.md)

Take $z=B D^{-1/6}$ with fixed $B$ large enough for the chosen $p$. Since $d\le a/(48D)$, for all sufficiently large $N$ one has $L\ge z\sqrt{48D/a}/(16a)$ and $1/L=o(z)$. Hence $L^4z^2\ge (48/a)^2 B^6 D/(16a)^4$. Since $D/\log N$ has a positive limit, the exceptional probability is eventually at most $N^{-p}$. Choosing $C>B/8$ gives $h=m+d\ge(C-B/8)D^{-7/6}$ on the stated interval. Alternatively choose $z>0$ fixed sufficiently small that $b<(2a/3-4z)/(32\cdot18)$. Then $L^4z^2\ge c\beta^2$ and $m+d\ge c_b/\beta$ eventually.

On the good spatial set the real Pfaffian is positive by mass continuation, and the inverse has norm at most $1/h$. The alternating $2k$-row covariance Pfaffian there is bounded in modulus by $h^{-k}$ for orthonormal rows, and the Gram determinant gives the same bound for unit rows. Thus $(1-\varepsilon) Z_{F_k}(T)\le h^{-k} Z_{\rm abs}(T)$ and $Z_m(T)\ge(1-2\varepsilon)Z_{\rm abs}(T)$ for the stated error $\varepsilon$. Signs of the physically integrated Ward insertions and admissibility of a tuned zero remain open.

## Temporal observables and the complete signed insertion

At each spatial site an independent change of gauge trivializes the temporal links on the open time chain. Their remaining ordered product is its Polyakov holonomy. Gauge invariance of the original action, oriented vacuum and spatial Haar measure implies that $Z_m(T)$ depends only on the conjugacy class of each of the $N^3$ holonomies. The rotations at their basepoints are independent. Under the product temporal Haar prior each holonomy is itself Haar, independently of the others. Thus the physical marginal of the holonomy class angles has density proportional to $Z_m(T)$ against the product of $(2/\pi)\sin^2\theta\,d\theta$ on $0\le\theta\le\pi$. The uniform lower sign ratio proven above survives conditioning on any measurable set of these angles with positive prior mass. No lower bound on the probability of the conditioning set enters.

For a $2k$-row contracted insertion with row-norm product and spectator bounded by one, write $A$ for its original signed spatial integral at fixed $T$. Write $A_{\rm abs}$ for the integral of the same Wick insertion using the absolute vacuum weight. The normalizations are $Z_m(T)$ and $Z_{\rm abs}(T)$ respectively. The spatial-zero set of the vacuum has Haar measure zero because the determinant is real analytic and the common witness is invertible. On its complement the unnormalized integrands differ only by the sign of the same vacuum. Pointwise their absolute values are bounded by $F_k$. The disagreement is supported on the bad spatial set, giving $|A-A_{\rm abs}|\le2\varepsilon Z_{F_k}(T)$. Therefore

$$
 \left|\frac{A}{Z_m(T)}-\frac{A_{\rm abs}}{Z_{\rm abs}(T)}\right|
 \le\frac{4\varepsilon h^{-k}}{(1-\varepsilon)(1-2\varepsilon)} .
$$

This applies to the absolute **Majorana sea**, which remains field-dependent. Pure Wilson sampling alone does not implement that vacuum weight.
