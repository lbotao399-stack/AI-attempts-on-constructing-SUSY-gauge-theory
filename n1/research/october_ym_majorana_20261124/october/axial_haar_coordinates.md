# Haar coordinates on the charged plaquettes

On the periodic lattice of side $n>1$, the October axial tree leaves $3V+1$ free links, where $V=n^4$ is the number of sites. Four free links are the handles of the torus. The other $3V-3$ form the source's set `swept`. For each swept link $e$, the source chooses a plaquette `charged e`. Its boundary contains $e$ exactly once. Every other swept link on that boundary has strictly smaller priority than $e$. These are the published `pays_here`, `pays_first` and four-edge assertions. [Axial construction](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/RANK/Axial.lean#L238-L303)

Fix a subset $s$ of the swept links and keep all links outside $s$ at their specified values. Replace each link in $s$ by the holonomy of its charged plaquette. This is a continuous bijection with continuous inverse on the finite product of group copies. To recover the original links, visit $s$ in order of increasing priority. At a given link with value $u$, its prescribed plaquette has the form $L u R$ or $L u^{-1}R$, where $L,R$ contain only fixed or already recovered links. For prescribed plaquette holonomy $v$, the two inverse formulas are

$$
u=L^{-1}vR^{-1},\qquad u=Rv^{-1}L .
$$

Both changes of a single variable preserve probability Haar measure. Integrating the last free variable first, and then continuing in reverse order, proves that the vector of charged holonomies has product probability Haar law for **every fixed exterior configuration**. Change of variables therefore also applies to every integrable complex function of the full configuration. In particular, after the source's gauge fixing sets the tree links to the identity, one may integrate the four handles and the $3V-3$ charged holonomies as independent Haar coordinates. The Wilson action is evaluated on the reconstructed links. It supplies the density multiplying this product Haar measure. [Conditional Haar invariance](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/RANK/Axial.lean#L278-L345)

The corresponding integral identity was checked in Lean for different continuous real tests $F_e$ and any continuous exterior insertion $q$. With $U$ the original link configuration, $d\mathrm{prior}$ the product Haar measure and $dG.\mathrm{probHaar}$ the one-link measure,

$$
\int q(U)\prod_{\substack{e\in s\\\mathrm{swept\ links}}}
 F_e\!\left(\mathrm{faceValue}(U,\mathrm{charged}(e))\right)d\mathrm{prior}(U)
=\left(\int q\,d\mathrm{prior}\right)
\prod_{\substack{e\in s\\\mathrm{swept\ links}}}\int F_e\,dG.\mathrm{probHaar}.
$$

If each plaquette has its own continuous weight between zero and one and $q\ge0$, retaining only the charged plaquettes gives an upper bound by the same product. Choosing $q=1$ and the same weight on all faces recovers the original `Axial.elimination`. For a complex Majorana insertion on a finite lattice the coordinate formula also transports its complementary Pfaffian, with its sign. Estimates on the transported density and its signed partition enter separately. [Lean factorization and elimination](OctoberAxialHaar.lean) · [Terminal partition bound](tree_haar_inputs.md) · [Signed insertion hypotheses](rank_determinant_source_review.md)
