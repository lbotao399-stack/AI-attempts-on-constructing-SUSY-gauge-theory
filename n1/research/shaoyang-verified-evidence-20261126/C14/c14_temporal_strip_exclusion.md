# C14: temporal seam holonomy exclusion with a spatial-strip action barrier

This is a deterministic statement on the original compact thermal stencil, and a restricted bound on the [same original weighted negative tail](c14_joint_weighted_tail_supplier.md). It neither changes the thermal spin sign nor interprets the auxiliary #161 spectral shift as a physical operator. It improves the tiny [total-action barrier](c14_flat_rounding_exclusion.md) on a specified holonomy sector only.

For a spatial column $x$, let $H_x$ be its fundamental positive-time cycle with quaternion scalar part $a_x=\tfrac12\operatorname{tr}H_x$, and write $w_x=|a_x|$. The original signed adjoint *temporal* shift on that column has eigenphases which are the $N_t$-th roots of the eigenvalues of $-\operatorname{Ad}H_x$. The neutral eigenphase of the latter is $\pi$ and the least absolute charged phase is $2\arcsin w_x$. The scalar Wilson temporal contribution therefore has exact lowest eigenvalue
$$
 k_t(x)=1-\cos\bigl(2\arcsin(w_x)/N_t\bigr).
$$
The spatial scalar terms are positive semidefinite. In particular if $\inf_x k_t(x)>\delta$, the actual $D_W(m)$ is strictly accretive for every $m\ge-\delta$ and its original oriented Pfaffian at $-\delta$ is positive. No physical pointwise inverse is needed. Conversely, a crossing at $-t$ with $0<t<\delta$ requires some column with $k_t(x)\le t$. This test alone cannot help when $\delta$ exceeds the largest possible temporal floor $1-\cos(\pi/N_t)$.

## A spatial-strip barrier that does not shrink as $\delta^4$

Let $x,y$ be connected by a simple spatial path of length $\ell$. Compare each successive time cycle by the elementary strip of $N_t$ oriented time–space plaquettes, conjugating by the transport along the spatial path. The time periods and gauge links in this comparison are periodic; the fermion thermal sign has already been used in $k_t(x)$. Product telescoping in the bi-invariant fundamental quaternion chord distance and trace invariance give
$$
 |w_x-w_y|\le
 \sqrt{N_t\ell\,S_\Omega/2},
$$
where $S_\Omega$ is the actual original action of the time–space strip of the path. For a shortest simple spatial path its elementary strips read distinct physical plaquettes. The factor $1/2$ is because each original plaquette contributes twice its squared chord. One may use $S_W$ for $S_\Omega$ without changing normalization. If every spatial column is within $\ell\le R$ of a column with $w\ge w_0$, and every chosen strip has
$$
 S_\Omega\le 2(w_0-w_1)^2/(N_t R),\qquad w_1<w_0,
$$
then all columns have $w\ge w_1$. If $1-\cos(2\arcsin w_1/N_t)>\delta$, the negative event is excluded. The anchor test uses **temporal holonomy**, not the earlier contractible-loop anchor energy; a noncontractible seam change cannot be counted as a local plaquette event.

At the original $N_t=N_s=42$, use $w_0=7/8$, $w_1=3/4$, and one fixed spatial reference column with $R=3\lfloor N_s/2\rfloor=63$. Since $2\arcsin(3/4)>3/2$, one has
$$
 1-\cos(2\arcsin(3/4)/42)>
 \frac{1}{2\cdot28^2}-\frac{1}{24\cdot28^4}
 >1/2592.
$$
Thus on this actual sector, negative Pfaffian at any $0<\delta\le1/2592$ implies $S_W>1/(32\cdot 42\cdot63)=1/84672$. This is much larger than the previous global $\delta^4$ barrier, but says nothing about the complementary reference holonomy sector $w<7/8$. The strip version replaces $S_W$ by a union of local strip barriers if there are enough safe reference columns.

## What remains in the original weighted integral

With the same $w=e^{-S_W/g^2}$, $P_+$, high singular product $R_>$, signed $Z_-$ and original negative indicator $1_{E_-}$, the joint low tail satisfies the valid split
$$
 W_{42}(u)\le
 \frac{\int wP_+R_>\,\mathbf1_{E_-}\mathbf1_{s\le u}
                    \mathbf1_{\{w_{\rm ref}<7/8\}}\,dU}{Z_-}
 +\frac{9^{6V}e^{-1/(84672g^2)}}{Z_-}.
$$
The last step pays the conservative inequality $R_>\le1$ on the identified exterior. The first term still needs a same-law weighted estimate; a pure Haar or unweighted Polyakov-loop probability is not sufficient. Even exact time-flat holonomies with $w=0$ can be sign-safe by the complete flat symbol, so near-cancellation of the seam is only a necessary event in this test, not a negative-Pfaffian label. Along a hypothetical additive mass scale $\delta\asymp g^2\asymp 1/\log N$ and $N_t\asymp N$, the temporal floor is at most $O(N^{-2})$; this restricted mechanism cannot give the required continuum absolute norm. A new bound on the negative-sector spectral weight or on the actual temporal/spatial relative insertion is still needed.

Run: python3 -I -B c14_temporal_strip_fixture.py. The replay checks the literal wrapped strip incidence and original action and Taylor constants; it does not sample a thermal gauge law.


A finer localization statement is available for the crossing vector itself. If $D_W(-t)\psi=0$ and $\|\psi\|=1$, then
$$
 \sum_x k_t(x)\|\psi(\cdot,x)\|^2\le \langle\psi,K\psi\rangle=t.
$$
For any $\gamma>t$, the columns with $k_t(x)<\gamma$ therefore carry at least $1-t/\gamma$ of this vector's mass. This is a temporal-column mass statement on the actual crossing subspace, not a density estimate for the tilted measure. In particular it retains the field-specific column structure instead of replacing the signed thermal operator by independent time slices.
