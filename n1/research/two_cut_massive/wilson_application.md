# Two separated fine-link replacements in the first Wilson block

Fix a real compact fine-link configuration on a four-torus with periods divisible by three, the periodic spatial and antiperiodic temporal spin structure, and real bare mass $|m_0|\le 1/2592$. Work in the original fine-link frame throughout. Write $Q$ for the fermion average over all 81 sites of each rooted cell, with coefficient $1/9$ and its prescribed forest transports. The lifted operator is $L=D_W(m_0)+Q^\dagger Q$. These conventions and the uniform gap are pinned at 87d00813a98f6242ccf32d16198f39d3de8b7e2f. [Wilson hopping and forest definitions, equations (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/87d00813a98f6242ccf32d16198f39d3de8b7e2f/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md) · [Complete compact inverse, equations (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/87d00813a98f6242ccf32d16198f39d3de8b7e2f/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md)

## Interpolating the genuine corners

Independently replace each of two distinct oriented fine links $e_i$ by an arbitrary $SU(2)$ value, replacing its reverse by the inverse and retaining the thermal seam sign on fermion transports. Let $X_i$ contain its two endpoints and every entire cell having a forest path through $e_i$. Assume $R=d(X_1,X_2)>0$ in the fine torus graph. In particular the edited sets of coarse fermion rows are disjoint. Denote the four configurations by $U_{ab}$, $a,b\in\{0,1\}$.

The hopping edit is supported on the two fine endpoints. Each summand $Q_c^\dagger Q_c$ uses a single cell row, so it changes under at most one edit. Both of its matrix endpoints lie in that cell. Thus $L_{ab}=L_{00}+aV_1+bV_2$, with $V_i=P_{X_i}V_iP_{X_i}$. Extend this formula affinely to $(s,t)\in[0,1]^2$. It equals the convex bilinear interpolation of the four genuine corner matrices, giving

$$
 \operatorname{Re}L_{st}\succeq\delta I,\qquad
 \delta=1/2592,\qquad \|L_{st}^{-1}\|\le 1/\delta.
$$

Only the four corners enter the pinned compact gap theorem. The auxiliary interpolation is performed on matrices. The norm bound at each corner gives $v_i=\|V_i\|\le 2(9+\delta)$, and $r_i=\operatorname{rank}V_i\le 12|X_i|$.

The eight Wilson hopping blocks per site have norm at most one. The forest pin contributes at most $81/81=1$ to each block row or column sum. These bounds hold for the convex interpolation. Both pin endpoints lie in the same side-three cell and hence at graph distance at most eight. The two forest transports may traverse up to sixteen links in total. The conjugation estimate uses the endpoint distance, so its parameters are $h=9$, range $8$,

$$
 \theta=\tfrac18\log(1+\delta/18),\qquad B=2/\delta.
$$

The mixed difference of the fine log Pfaffian (a continuous logarithm on the interpolation square) therefore has magnitude at most

$$
 b=\tfrac12\min(r_1,r_2)v_1v_2B^2 e^{-2\theta R}.
$$

The four-corner ratio of the oriented fine weights differs from one by at most $e^b-1$. Common canonical measure factors cancel in this ratio. [Two-cut lemma, equations (1)–(2)](README.md#fixed-background-theorem)

## Complete source polynomial at the same corners

Order the odd variables as $z=(\eta,\chi)$, with the full fine source first and retained coarse spinor second. Let $C_f,C_c$ be the on-site charge matrices in the two spaces. At each corner define

$$
 A=-C_f L,\qquad F=(I,\,-\sqrt3 C_f Q^\dagger),\qquad
 H=\operatorname{diag}(0,-3C_c),\qquad G=L^{-1}.
$$

With $K=H+F^T A^{-1}F$, the $\eta\eta,\eta\chi,\chi\chi$ blocks of $K$ are respectively

$$
 -G C_f^{-1},\qquad \sqrt3 GQ^\dagger,\qquad
 -3 C_c+3 C_c QGQ^\dagger .
$$

Indeed $A^{-1}=-GC_f^{-1}$, $C_f^T=-C_f$, and $Q$ is real in the adjoint representation with $QC_f=C_cQ$. This recovers all three terms of the original exponent $z^TKz/2$, with the bilinear transpose and left source convention. The constant coarse contact $H$ has zero mixed difference. [Pinned exact density, equation (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/87d00813a98f6242ccf32d16198f39d3de8b7e2f/n1/research/stage40_followup_20261124/compact/global_compact_sources_and_surgery.md)

Interpolate $F$ affinely from the corners using the disjoint row edits. Its $i$-th increment has fine output supported on $X_i$, with norm $\ell_i\le2\sqrt3$. Each interpolated $Q$ has norm at most one by convexity, giving $\|F\|\le2$. Apply the lemma with charge matrix $-C_f$. For the alternating corner difference the resulting bound is

$$
 \|\Delta_{12}K\|\le
 2B e^{-\theta R}
 (\ell_1+2v_1/\delta)(\ell_2+2v_2/\delta).
$$

Every degree-$2j$ coordinate coefficient in the normalized double ratio of these four fixed-link densities has magnitude at most $e^b\|\Delta_{12}K\|^j$. This includes the full fine-source contractions and the retained spinors. All estimates are for the first bare block with the indicated link replacements. A deletion of Wilson plaquette or gauge-block factors in an interpolated gauge integral changes other weights and domains. To use a connected bound after integration one must additionally estimate the normalized gauge covariance, the mixed gauge/block factor, and the sums required by the joint norm. This application leaves the milestone score unchanged. [Two-cut lemma, equations (4)–(7)](README.md#source-map-and-direct-contact)
