# Exact native link dependence of a tree-dressed odd packet

Fix a rooted lattice tree and a real spatial profile \(\sum_x f_x^2=1\). Form the normalized three root-color Majorana vectors by parallel-transporting each site's adjoint color along the tree and weighting by \(f_x\). Their Clifford product, times \(i\), is the gauge-invariant Hermitian unit odd mark \(O(U)\). All norms in this note use the **normalized fermion trace at fixed links**, not the physical interacting unequal-arc thermal weight.

When one link \(\ell\) changes, its descendant site vectors rotate by a common \(R\in SO(3)\) in the root color frame. Let \(q_\ell=\sum_{x\in{\rm desc}(\ell)}f_x^2\). The cross frame Gram is \((1-q_\ell)I+q_\ell R\). Fermionic normalized trace of two unit grade-three blades is their cross Gram determinant. The eigenvalues \(1,e^{\pm i\theta}\) then give
\[
 {\rm tr}_{\rm norm}(O(U)O(U'))=1-2q_\ell(1-q_\ell)(1-\cos\theta),\quad
 \|O(U)-O(U')\|_2^2=4q_\ell(1-q_\ell)(1-\cos\theta).
\]
This is a finite-link identity with no gauge-energy approximation. Root-near edges with \(q_\ell\approx1\) are discounted; near a global root-color rotation the determinant does not move. With normalized adjoint infinitesimal rotations, summing the three color derivatives and all tree links gives \(6\sum_\ell q_\ell(1-q_\ell)=3\mathbb E_{x,y\ {\rm iid}\sim f^2}d_{\rm tree}(x,y)\). The equality follows by writing the path distance as the number of edge cuts separating two samples. For the uniform whole-volume profile on a 3-dimensional \(N\)-torus the coordinate-graph lower bound gives at least \(9(N^2-1)/(4N)\) for all \(N\), and \(9N/4\) if \(N\) is even, independently of tree choice. A local packet can instead be dressed on a tree of diameter \(O(L)\) in a box of side \(L\), giving an \(O(L)\) cost.

For one central Wilson link update let \(r_1(\beta)\) be its spin-one normalized character multiplier: \(\mathbb E(1+2\cos\theta)=3r_1(\beta)\). Its one-link mean squared change is exactly \(6q_\ell(1-q_\ell)(1-r_1(\beta))\), independent of other fixed tree links. This quantifies a cost of tree dressing in the reference metric. Separating it from a low-energy native AP Markov/transfer estimate remains necessary: the actual trace includes the physical signed weights, both temporal arcs, and a simultaneous fermionic kinetic response.
