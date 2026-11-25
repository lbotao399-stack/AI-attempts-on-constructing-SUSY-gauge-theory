# Raw-site limits of the funded Wilson hierarchy

Fix the funded family $C$ and one extracted hierarchy $T$ at a simple gauge group and positive input. Let $v$ represent a finite word of quotient fields. At fixed physical period $p$, let $f_p$ be its full-cutoff row. If $s(i)\to\infty$ and the physical tags of the prescribed lattice tuples $u_i$ converge to $x$, with distinct insertions modulo the period, then

$$
\lim_{i\to\infty}C.\mathrm{finiteMoment}\bigl(s(i),p,v,\mathrm{wrap}(u_i)\bigr)=f_p(x).
$$

The row is smooth across coordinate ties and periodic seams. The empty difference list in the accepted position theorem gives the raw values. Every fixed finite list of normalized forward, backward or centered lattice differences converges at full cutoff to the corresponding iterated directional derivative of this same row. On every compact set inside the fixed-period noncollision domain, the raw-site error converges to zero uniformly over all lattice tuples whose physical tags lie in that set. Indeed, any sequence of violating tags has a subsequence converging inside the compact. Full-cutoff convergence along this subsequence and continuity of the row contradict the violation. [Position theorem](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Profiles.lean) · [Compact raw-site proof](OctoberWilsonRawSiteBounds.lean)

Fix a compact set $K$ of pairwise distinct Euclidean configurations. Thicken $K$ inside the noncollision domain. On this thickening the physical separation has one positive lower bound for every sufficiently large period. The funded first-difference bounds therefore give constants $B\ge0$, $r>0$ and a mesh threshold independent of all sufficiently large periods. With $z_u$ denoting the physical tag of the lattice tuple $u$ and $z_u\in K$, the coordinate-path estimate gives

$$
\bigl|C.\mathrm{finiteMoment}(N,p,v,\mathrm{wrap}(w))
      -C.\mathrm{finiteMoment}(N,p,v,\mathrm{wrap}(u))\bigr|
\le B\,\lVert z_w-z_u\rVert \qquad (\lVert z_w-z_u\rVert\le r).
$$

Sending the full mesh cutoff to infinity gives an equicontinuous family of period rows on each separated compact. At points with distinct projections in every coordinate, the subsequence used by the extracted table identifies $f_p$ by uniqueness of its fixed-period limit. These generic points form a dense set. Equicontinuity extends their outer limit to every separated compact, and the smoothness of the extracted correlation identifies the extension. [Funded difference bounds](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Literal.lean) · [Compact extension](OctoberWilsonRawSiteBounds.lean)

For the extracted period sequence $p(k)$ of this same hierarchy, every $\varepsilon>0$ satisfies

$$
\exists k_0\;\forall k\ge k_0\;\exists N_0\;\forall N\ge N_0\;\forall u\text{ with }z_u\in K,\qquad
\left|C.\mathrm{finiteMoment}(N,p(k),v,\mathrm{wrap}(u))-
T.\mathrm{correlation}(\mathrm{none},T.\mathrm{project}\circ v,z_u)\right|<\varepsilon .
$$

Here $N_0$ may depend on $k$. For a countable list of arities, words, separated points $x_j$ and tolerances $\varepsilon_j>0$, the volume floors $k_0(j)$ can be chosen strictly increasing. Each volume floor precedes the choice of the lattice-site path approaching $x_j$. The mesh threshold for that path also depends on its convergence rate. [Physical fields and cutoff quantifiers](OctoberWilsonRawSites.lean)
