# Physical Wilson plaquette and clover fluctuations in the signed interval

OpenAI Codex for Li Botao. Take the cubic physical refinement $g^2=K/\log N$, $\beta=4/g^2$, and $-d_0(\beta)/2\le m\le 1/2592$ in the [signed local resampling theorem](physical_running_local_resampling.md). Every limit below is uniform over those masses and the selected elementary plane and base site. Both electric and magnetic planes use the actual original thermal ensemble.

## Elementary plaquette

For any elementary plaquette $P$ write $q_P=\operatorname{tr}_{\bf2}U_P/2$. Select any one of its links; given the exterior, $\{\beta(1-q_P)\le y\}$ is a spherical cap centered at a particular unit quaternion, possibly after inversion. For the pure conditional $e^{t\langle q,U\rangle}$ its probability is maximal at fixed radius when that center is $q$: the cap centered there selects the largest density values of its Haar volume. Its centered probability increases with $t$, by the monotone likelihood ratio in $\langle q,U\rangle$. The physical staple has $t\le6\beta$. Thus the conditional law of $\beta(1-q_P)$ dominates in increasing probes the centered scalar law of $\beta(1-\cos\theta)$ at $t=6\beta$. In that centered law $\sqrt t\sin\theta$ times the uniform angular direction tends to the standard three-dimensional normal, while $\cos\theta\to1$. The scalar limit is $|Z|^2/12$, where $Z$ has independent standard normal components.

Return to the original measure by [total variation resampling](physical_running_local_resampling.md); its exterior negative variation tends to zero. For every bounded continuous increasing function $f$ this gives
$$
 \liminf_{N\to\infty}\langle f(\beta(1-q_P))\rangle_m
                       \ge {\mathbb E}f(|Z|^2/12).
$$
The same lower comparison for a nonnegative exterior spectator of supremum one multiplies the limiting reference expectation by its actual exterior expectation, with an error tending uniformly to zero. Use $f(y)=\min(y,M)$ and then $M\uparrow\infty$. Since $0\le\beta(1-q_P)\le2\beta$ and the total negative mass is $O(\varepsilon)$ with $\beta\varepsilon\to0$,
$$
 \liminf_{N\to\infty}\beta\langle 1-q_P\rangle_m\ge\tfrac14 .
 \tag{1}
$$
The coefficient $1/4$ is the value of the extremal centered one-link conditional used in this inequality. Determining the unconditional coefficient also requires the reference plaquette contribution. The spatial and electric [pressure bounds](physical_running_pressure.md) and [electric derivative](physical_running_force.md) give a uniform upper bound on this same normalization.

## All four corners of the original based clover

For a plane at a base site let $F$ be its [original anti-Hermitian clover](../../../stage30_20261124/wilson/ward/current_and_ward.md), with components $F^i$ in the generators $-i\sigma_i/2$. Write each of its four based, oriented plaquettes as $W_p=u_p I+i v_p\cdot\sigma$ with real scalar and three-vector. Then the actual three-vector of components is $-\tfrac12\sum_{p\;{\rm clover}}v_p$. In planar coordinates centered at the base site choose the four positive links
$$
 (1,0)\to(1,1),\quad(-1,1)\to(0,1),\quad
 (-1,-1)\to(-1,0),\quad (0,-1)\to(1,-1).
$$
For large $N$ each belongs to exactly one of the four clover squares and no elementary plaquette contains two selected links. The selected links have distinct endpoints; the two parallel pairs lie on lines at distance two. The criterion holds also in the transverse coordinate planes. Let $F^{\rm ref}$ denote the same clover with these links set to their four respective maximizing staple directions, determined solely by the exterior. At vanishing staple choose any measurable unit quaternion, since that exterior will be discarded.

If $G$ is a three-dimensional centered normal of covariance $I_3/24$, the centered clover obeys
$$
 \left\langle \phi\!\left({\rm ext},(F-F^{\rm ref})/g\right)\right\rangle_m
 -\int {\mathbb E}_G\phi({\rm ext},G)\,d\nu_{\rm ext}
                   \longrightarrow0                                \tag{2}
$$
uniformly for measurable exterior dependence, $|\phi|\le1$ and Lipschitz constant at most one in the three color components. Both occurrences of $F$ as color input mean its three components. The same comparison holds with any of the original finitely supported Majorana tensors of the [resampling theorem](physical_running_local_resampling.md), with its own exterior marginal and fixed fine support cardinality.

Indeed after resampling, the four relative quaternions are independent given the exterior. Write the relative quaternion of the $p$th corner as $s_p+i\xi_p\cdot\sigma$, using the fixed exterior conjugation or inversion that brings its product with $W_p^{\rm ref}$ to the base. For $t_p\ge\beta$ its vector $\sqrt{t_p}\xi_p$ is within $C/\sqrt\beta$ in total variation of an isotropic standard normal, independently at the four corners. Also $\mathbb E(1-s_p)\le C/t_p$ by the radial moment bound for this conditional. The complement where one of the four staples is below $\beta$ has vanishing exterior absolute mass.

In the resampled absolute variation the reference plaquette $W_p^{\rm ref}$ tends to identity in $L^1$: the physical absolute expectation of $1-q_P$ is $O(B/\beta+\varepsilon)$, transfer of the bounded chord to the resampled law costs its variation error, and the reference link differs in mean chord by $C/\sqrt\beta$ on the retained exterior. Here $B=1+(N^{-1}+N^{-4})\log\beta$. The same argument for fixed supported Majorana tensors uses their good-set $C_s|P_m|$ bound and their own bad-set $O_s(\varepsilon)$ estimate. Moreover $t_p/\beta\to6$ in the exterior absolute mean by the staple estimate in that theorem.

Multiplying the relative quaternion by $W_p^{\rm ref}=u I+i v\cdot\sigma$ gives
$$
 v_p-v=(s_p-1)v+(uI\pm[v]_\times)\xi_p ,
$$
where $[v]_\times$ is the linear map taking the cross product with $v$; the sign depends only on its order. The first term multiplied by $\sqrt\beta$ has conditional first moment at most $C/\sqrt\beta$. The matrix in the second term tends to identity in exterior absolute mean. The pure conditional standardized vector has uniformly bounded first moment by its radial integral; exterior rotations of its isotropic limit preserve the normal law. Finally $g^{-1}F=-\sqrt\beta\sum_p v_p/4$. Replacing $\sqrt{\beta/t_p}$ by $1/\sqrt6$ costs an error tending to zero in the same mean on $t_p\ge\beta$. The four independent unit Gaussian contributions thus have total covariance $4I_3/(16\cdot6)=I_3/24$. This proves (2).

For each fixed $M>0$ the translated test $\min(|y+F^{\rm ref}/g|^2,M)$ has supremum and Lipschitz bounds independent of the exterior. Its Gaussian expectation is minimal at zero translation, since centered Euclidean balls select the highest values of a decreasing radial Gaussian density. Passing from the exterior absolute measure back to its signed marginal costs $O(M\varepsilon)$. The original squared clover components sum to $-2\operatorname{tr}_{\bf2}F^2$, and their normalized sum is bounded pointwise by $C\beta$. Removing its truncation therefore costs at most $C\beta\varepsilon$ in the lower bound. Increasing $M$ gives
$$
 \boxed{\displaystyle
 \liminf_{N\to\infty}\frac{\langle-2\operatorname{tr}_{\bf2}F^2\rangle_m}{g^2}
            \ge\tfrac18 .}                                        \tag{3}
$$
For one fixed unit color projection its corresponding bound is $1/24$. The upper bound is finite by the four incident physical plaquette defects and the signed-weight comparison. Equation (2) separates the determined local fluctuation in each genuine electric or magnetic clover from its exterior-dependent reference. A separated mixed Ward projection also contains correlations of these reference clovers with the original gluino and the spectator.
