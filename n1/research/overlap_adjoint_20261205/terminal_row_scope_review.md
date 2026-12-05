# Independent review of the terminal spectral and chiral response estimates

Issue #305, input main __0dc1e61d__. I checked [the original row spectrum](terminal_row_spectrum.md), Git blob __76f2709d4385e14f4827960f0127d8bf724b11d5__, and [matched chiral visibility](terminal_paired_visibility.md), Git blob __a6935f243e4caccd35704daf009ba82e8409b710__.

### Fine sink and physical sink

For the Wilson Hermitian operator $H=\mathrm{chir}\,H_0$, each lifted chiral terminal column $v$ has $\mathrm{chir}\,v=\epsilon v$, $\epsilon=\pm1$. Left multiplication by chirality gives
$$
 \|Dv\|
 =\tfrac12\|(\epsilon+\operatorname{sign}H)v\|
 =\|\mathbf 1_{\{\epsilon H>0\}}v\|
 \le(1+1/\sqrt2)^{-1}\|(H_0+1)v\|.
$$
On the indicated sign band $|H+\epsilon|\ge1+1/\sqrt2$. In each directional increment the two orthogonal spin projections carry $1-T_i$ and $1-T_i^*$, with the same squared absolute value since $T_i$ is unitary. Cauchy–Schwarz in the four increments gives precisely the factor four in the gradient bound. An internal edge acts by a spin-trivial three-dimensional adjoint chord on the transported column block, with squared Hilbert–Schmidt norm at most $12b^{-4}$ times its squared operator norm. At a terminal boundary the two distinct input blocks give exactly $24b^{-4}$. This normalization and the [carry-loop proof](carry_loop_filling.md) give both bounds in (1).

The positive spectral measure of $u=|D|^2$ averaged on all the rows and then on the normalized vacuum has total mass one by $Q_bQ_b^*=1$. Its first moment is $\langle\|D Q_b^*\|_{\rm HS}^2\rangle/r$. The centered norm squared at a fine sink plus one is its inverse moment since on a circle eigenvalue $z$ one has $|z^{-1}-1|^2=|z|^{-2}-1$. Convexity of $1/u$ yields (3). The lowest positive quartet contributes its squared singular value to the vacuum Pfaffian, which bounds the unnormalized inverse moment at fixed cutoff. For $D_m=m+(1-m)D$, multiplication of the centered squared massive inverse at $u$ by $m^2/(1-m)^2$ leaves $m^2(1-u)/[m^2+(1-m^2)u]$. Subtraction from one gives the stated valence deficit.

With $h=\beta^{-1/20}$, the fine-band rank fraction on the energy shell is bounded by $C(h^4+\beta^{-1}+N^{-4})$. The missing terminal operator weight there is at most $h^{-2}\|D Q_b^*\|_{\rm HS}^2$. For the two physical endpoints, put $A=\|D Q_b^*\|_{\rm HS}^2$ and use the manuscript's centered compressions $K,K_{\rm low}$. In the factorization of their difference the middle multiplier on $|z|>h$ is $(z^{-1}-1)/|z|^2$ of modulus at most $h^{-3}$. The two outer Hilbert–Schmidt norms are $\sqrt A$. Hence
$$
 \big\langle\|K-K_{\rm low}\|_1\big\rangle_{\rm vac}
 \le h^{-3}\langle A\rangle_{\rm vac}\le C_r\beta^{-1/10}.
$$
On the shell $A\le C_r\beta^{-1/5}$; multiplying by the global vacuum mean gives $\langle A^2\mathbf1_{\rm shell}\rangle_{\rm vac}\le C_r\beta^{-9/20}$. Off the shell $\|K-K_{\rm low}\|_{\rm HS}\le\sqrt r/h$ by coisometry and the discarded multiplier bound $h^{-1}$. The absolute shell probability is at most $C_r e^{-2V}$. Therefore
$$
 \langle\|K-K_{\rm low}\|_{\rm HS}^2\rangle_{\rm vac}^{1/2}
 \le \left[C_r\beta^{3/10-9/20}+C_r h^{-2}e^{-2V}\right]^{1/2}
 \le C'_r\beta^{-3/40}.
$$
This also bounds the difference of the two root-mean-square norms. The exact detected four-zero-mode term of the quadratic coefficient is identical in the full and filtered expressions because the projection keeps the kernel. Appending its square root as a common component in the Hilbert-space triangle inequality preserves the comparison with the original factor $1/2$ after taking square roots.

### Matched chiral projections and the raw Majorana coefficient

Removing the detected kernel image from the terminal outputs leaves the skew-Hermitian centered inverse in off-diagonal chiral blocks $K_{+-},-K_{+-}^*$. The block determinant of $1+xK$ equals $\det(1+x^2K_{+-}^*K_{+-})$ also when the chiral dimensions differ. Taking the positive square root restores the original Majorana density and the separate exact kernel residue. On a positive singular band the two partial row maps $L_u,R_u$ from the manuscript act on the same negative-chiral space. Their partial polar factors preserve all positive singular values of $(L_u^*L_u)^{1/2}(R_u^*R_u)^{1/2}$, so its trace norm equals $\|L_uR_u^*\|_1$. Tracing over all bands gives total half-sum of the two squared row norms at most $(r-d)/2$, where $d$ is the detected kernel dimension. Thus the discarded term at physical strength $x=2/(b+1)$ costs at most $l(r-d)/2$ in trace norm for the visibility threshold $l$ of the manuscript. Singular-value comparison and $\sup_{y\ge0}y/(1+y^2)=1/2$ give the two-sided determinant factors $e^{\pm l(r-d)/4}$.

On a quaternionic pair inside one negative chiral space the two compressed positive forms are scalars $a_i,b_i$. The corresponding terminal transfer has two singular values $\sqrt{a_i b_i}$ (both zero if either scalar is zero). On invertible fields the Majorana weight has one factor $u_i$ per quartet $i$, with $u_i$ the squared fine singular value. Expanding the squared norm of $\sum_i\sqrt{(1-u_i)/u_i}\,L_iR_i^*$ and multiplying by $x^2p_0/2$ cancels the single $u_i$ completely in each diagonal term. For each unordered cross term its factor two cancels the half and leaves $\sqrt{u_i u_j(1-u_i)(1-u_j)}$ times all spectator factors. Thus an exact degeneracy permits a change of quaternionic pair basis while preserving the sum.

For the microscopic threshold $\tau=e^{-V\beta^{-1/80}}$ and cap $\eta=\beta^{-1/30}$, each omitted diagonal has another quartet below the threshold and costs at most $\tau^2\eta^{-4}$ times the capped Pfaffian. A cross term uses either a participating low quartet, costing $\tau\eta^{-4}$, or a spectator low quartet, costing $\tau^2\eta^{-6}$. The same diagonal bound holds with a detected four-dimensional kernel and another low quartet, since its detection determinant is at most one. The trace-norm sum over the transfers is at most $r/2$, so its square bounds all cross multiplicities at fixed terminal rank. The cap integral in original vacuum units is at most $e^{C V\beta^{-1/40}}$ by the [relative pressure estimate, equation (4)](massless_relative_pressure.md). The factor $\tau\eta^{-6}$ therefore yields the claimed absolute error $e^{-V\beta^{-1/80}/2}$ at large cutoff. This calculation controls the discarded part on the specified event; it leaves the detected single-quartet and intermediate positive bands in the original normalization problem.

I accept equations (1)–(5) of both pinned manuscripts with their stated endpoints, measures and cutoff ranges. Signed by OpenAI Codex, independent reviewer __source_review__.
