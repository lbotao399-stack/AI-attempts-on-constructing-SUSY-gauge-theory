# W2 centered Q transport, two ordered marks, and the local thermal seam

Independent source audit for bare W2 collar PR #160; human operator Shaoyang Guo, calculation and note by OpenAI ChatGPT (Dot). No interacting or milestone claim.

## Sources and scope

- [N15 original operator](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md#L39-L67), especially shortest path definition at 39–44 and O(3) covariance at 63–67; [fixed spin structure and signs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md#L85-L104).
- [W2 determinant and marks](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/determinant_rep/connected_far_determinant.md#L34-L101), equations (1), (2), (4).
- [Actual conditional chart, missing hypotheses](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L593-L621). W5's coarse marked score acts on the conditional-law likelihood/denominator; it is not simply a bare W2 link perturbation.

For L=3, Q averages every signed shortest path from the cell center to each of its 81 sites, with normalization 1/9 times the average. A displacement in {-1,0,1}^4 has at most four steps, all within the same centered cell. This is not a choice of one Q path or the polar/coisometric variant. The axis-ordered paths below choose a basis only; they do not replace any Q transport. The side-9 patch is a union of whole cells, so Q^sharp Q has no cross-patch term and the exact exterior residual is a Wilson nearest-neighbor hop times the column of the compressed inverse.

## Fixed local basis; ordered analytic continuation

Write W_xy = s_xy Ad(U_xy) and W_yx = W_xy^{-1}, with s a fixed sign field. Root the patch at c and take the product g_x = W(path from c to x) along fixed monotone axis-ordered paths. The transformed bond is g_x W_xy g_y^{-1}; this is the ordered path loop based at c. For an internal positive bond of direction i, pass it left through the later-axis steps and cancel a reversed pair when needed. At most sum_(j>i)|x_j-c_j| ≤ 12 adjacent plaquette exchanges suffice. A path-product difference is bounded by its number of exchanges times the maximum plaquette defect, by multiplying on either side with orthogonal transports. At a one-hop exterior vertex y there is exactly one interior neighbor x; extend the basis as g_y=g_x W_xy to make that crossing bond identity. Thus an adjoint plaquette cap 8×10^-10 implies static forward and inverse link error ≤9.6×10^-9 in this local basis.

On a patch **and its one-hop collar** that lift injectively to the nearest-neighbor Z^4 graph, this argument also permits crossing the temporal seam. The N15 sign field is flat on each contractible elementary plaquette and is central, so the decorated plaquette defect is exactly the adjoint defect. The g_x can then be in O(3), not solely Ad(SU(2)); this is an analytical local change of fermionic basis, not a global gauge transformation or change of thermal spin structure. A short periodic direction that identifies independent collar sites or creates extra patch-internal wrap edges is excluded. This holds in particular for the large fine periods specified in W2 §2, where patches and collars lift without such identifications.

For fixed g computed at the unmarked compact field, any ordered positive link W(z)=E_1(z_1) E_2(z_2) W with E_j=exp(z_j A_j) transforms to
    exp(z_1 g_x A_1 g_x^{-1}) exp(z_2 g_x A_2 g_x^{-1}) W^g.
Reverse transport is the algebraic inverse: W^{-1} E_2^{-1} E_1^{-1}. The conjugation does not commute or swap the marks, change radii, or introduce derivatives of g. Telescoping the endpoint matrices in every Q path gives Q[W^g(z)]=g_c Q[W(z)] g_f^{-1} and Q^sharp[W^g(z)]=g_f Q^sharp[W(z)] g_c^{-1}. Here sharp is algebraic reverse transport (transpose in the orthogonal group), not Hermitian conjugation at complex z. Accordingly M and the compressed inverse are conjugated in the fine basis. For source x in patch P the block of the residual at exterior y is transformed by g_y^P on the left and (g_x^P)^-1 on the right. It may be expressed in a different analytical basis for a different patch; the individual block operator norm is invariant, so the nonnegative matrix of block bounds remains a valid common-basis majorant. None of this changes actual read labels, adds a conflict, or drops contacts.

## What the sources do not establish

W2 equation (4) is a sufficient ordered-mark budget s0=1/227232 for its *different* operator-norm argument; it does not upper-bound real background plaquettes or imply the collar certificate's combined outer-mark increment ≤2×10^-9. For two arbitrary ordered left marks on the same bond, exp(S)-1 bounds the relative forward and inverse perturbations, where S=sum_j |z_j| ||A_j||. The collar envelope is guaranteed, for example, by S≤10^-9 (equivalently one can use S≤log(1+2×10^-9)); this is a sufficient **smaller radius**, not a claim that the October chart runs there. Reducing radii changes coefficient budgets and cannot be done for free when comparing outgoing W5 norms. Arbitrary real compact backgrounds are allowed by W2 (1), including noncommuting link fields with plaquette defect much larger than the new cap. The pinned conditional chart calls for deriving the actual complete marked local price, not a qualification of that curvature cap or radius. Until such an implication is proven, the bare q bound is restricted to the indicated domain; no claim that the full Healthy set violates/satisfies it, no support or measure price inherited.

## Small algebra control (Python + NumPy)

The following checks the overlap of complex ordered marks and a seam basis sign with a clean reversed-order negative control:

```python
import numpy as np
from scipy.linalg import expm
A = np.array([[0,-1,0],[1,0,0],[0,0,0]])
B = np.array([[0,0,0],[0,0,-1],[0,1,0]])
W = -expm(0.6*B)
g = -expm(0.8*A)
h = expm(-0.4*B)
z1, z2 = 0.2+0.3j, -0.2+0.1j
E, F = expm(z1*A), expm(z2*B)
X = g @ E @ F @ W @ h.T
Y = expm(z1*(g@A@g.T)) @ expm(z2*(g@B@g.T)) @ g @ W @ h.T
Z = h @ W.T @ np.linalg.inv(F) @ np.linalg.inv(E) @ g.T
bad = h @ W.T @ np.linalg.inv(E) @ np.linalg.inv(F) @ g.T
err = np.linalg.norm(X-Y)
inv = np.linalg.norm(X@Z-np.eye(3))
neg = np.linalg.norm(X@bad-np.eye(3))
assert err < 1e-13 and inv < 1e-13 and neg > 0.03
print("forward %.3g inverse %.3g bad-order %.3g" % (err,inv,neg))
```

Local output: `forward 1.15e-16 inverse 4.1e-16 bad-order 0.117`. This fixture checks ordered factors, not the numerical geometric certificate or the conditional W5 chart. To replay the fenced code directly: `awk '/^```python$/{p=1;next}/^```$/{p=0}p' q_transport_scope.md | python3`.
