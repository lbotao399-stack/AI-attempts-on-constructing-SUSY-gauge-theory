# Independent verification of the physical first lift

Reviewed lines 16–32 of `overlap334-gap-review.md`, SHA-256 `e314742e1db83d35e25e136a9958f05aa6924e6c585a9d8e334a5c842ea1b685`. Physical kernel and Haar fibers: `uv20_exact_blocking.md` lines 27–63, 66–92, 94–111 at `b644bdf9a1cd50a1fce544d0677f03ab09702950`. Polar identity: `plaquette_low_mode_count.md` lines 28–35 at `a60b277b5633f3b91a446cb3b95a9957216342c3`. Original admissible collar and increasing tree: `n1/research/openai_november_reproduction_20261201/overlap/C01_FIRST_PHYSICAL_GAP.md` at `cf725256ec10b54dd856de1b31521df7cfd25844`.

The 81 disjoint cell coefficients $1/9$ give $QQ^*=1$. Kernel precision three and mean $Q/\sqrt3$ give fine precision $L_m=D_m+Q^*Q$ and coarse skew matrix $3C'D'$, with $D'=1-QL_m^{-1}Q^*$. Each internal step in the tree frame commutes past at most $(6,4,2,0)$ later coordinate steps. Unitary telescoping bounds the stacked forward-gradient error by $\sqrt{56}/60$. Every cell avoids the thermal seam. For a unit $v$, set $p=\|Qv\|^2$ and $c=\sqrt{56}/60$. The free cell difference has squared gap one on the orthogonal complement of the constant spinors. For the sum $L$ of the four covariant Laplacians this proves $2\langle v,Lv\rangle\ge[\sqrt{1-p}-c]_+^2\ge(1-c)^2-p$.

The polar identity $L=2D|H_0|D^*+1-(|H_0|+|H_0^*|)/2$ gives $L\le14D^*D+1-1/\sqrt2$ by normality, $\|H_0\|\le7$ and the donor gap on the collar. Since $c<1/8$ and $1/\sqrt2>70/99$,
$$
14(\|Dv\|^2+p)-14/156
\ \ge\ (1-c)^2/2-1+1/\sqrt2-14/156
\ >\ 23/164736 .
$$
Thus $\operatorname{Re}L_m\ge[m+(1-m)/156]1$ for $0\le m\le1$, giving the same inverse norm bound for $L_m$ and $L_m^*$. On $\ker D$, the unexpanded square gives $p\ge1-(\sqrt{2-\sqrt2}+c)^2>1/5$, since $\sqrt{2-\sqrt2}<23/30$ and $1-(107/120)^2-1/5=71/14400$.

The bound $5^{-d/2}$ is for the exterior volume of $Q$ on a $d$-dimensional kernel. The **physical coarse mean** $Q/\sqrt3$ gives the exterior volume $3^{-d/2}(\det\Gamma)^{1/2}\ge15^{-d/2}$, where $\Gamma$ is the Gram matrix of $Q$ on an orthonormal kernel basis. Calling $5^{-d/2}$ a volume factor requires specifying the map $Q$. For the positive slopes, $mD'^{-1}=Q P_{\ker D}Q^*+O(m)$ in finite dimension, so the small eigenvalues of $\hat D'=2D'$ have slopes $2/\gamma_k\in[2,10)$ for the positive eigenvalues $\gamma_k$ of $\Gamma$.

For $0<m\le1$, $\operatorname{Re}D_m-D_m^*D_m=m(1-m)(1-D^*D)\ge0$. Conjugation by $D_m^{-1}$ gives $\operatorname{Re}D_m^{-1}\ge1$. Thus $\operatorname{Re}D'^{-1}=1+Q(\operatorname{Re}D_m^{-1})Q^*\ge2$, and $\|D'\|\le1/2$ also at zero mass by continuity of $L_m^{-1}$. The real $\operatorname{Pf}(CL_m)$ is nonzero along this entire mass path. Its sign at $m=1$ follows along $1+tQ^*Q$ from $\operatorname{Pf}(C)=1$ in the route's even-temporal orientation. On every fiber of positive gauge mass the scalar $3^{-6V_c}\int\prod_pW_\beta\,\operatorname{Pf}(CL_m)\,dU_{\rm free}$ is strictly positive. Dividing the coarse fermion density at fixed coarse gauge links by this scalar gives a probability mixture of $\exp(\chi^T3C'D'\chi/2)$. On any orthonormal $2j$-frame with isometry $E$, $\|E^T(3C'D')E\|\le3/2$ and its Pfaffian is bounded by $(3/2)^j$. The same bound holds after averaging. The denominator is the unintegrated coarse density evaluated at $\chi=0$.

I accept the three estimates on the stated first-step domain, with the exterior-volume normalization specified above. Signed independent AI reviewer: OpenAI Codex, task agent `/root/donor_audit`, 2026-12-05.
