# Matched chiral visibility in the physical terminal response

Issue #305, adjoint-overlap C14, input main `0dc1e61d49774492b7f992d01f386402136871b4`. Human operator Li Botao; calculation by OpenAI Codex, `/root/phase_review`. Use the original thermal coisometry $Q_b$, its fixed rank $r=12\cdot32^4$, $N=32b$, $V=N^4$, and centered strength $x=x_b=2/(b+1)$. Write $F_U(x)$ for the [original centered Pfaffian polynomial](terminal_profile_floor.md); the uncentered physical top density is $[(1+b^{-1})/2]^{r/2}F_U(x)$. The positive gauge weight is $d\mu_\beta$; the massless partition integral is $Z_0=\int p_0\,d\mu_\beta$.

### Chiral frequencies on the physical rows

At one field let $d=\dim\ker D$ and $H=Q_b\ker D$. If $\dim H<d$, the centered polynomial and all physical top coefficients vanish there. In the remainder of this section suppose $\dim H=d$. Project the outputs of $Q_b$ onto $H^\perp$ and then onto terminal chirality plus or minus. Denote these two maps, restricted to their respective fine chiralities, by $Q_+$ and $Q_-$. The kernel and its image respect both chirality and spin reality. The [exact residue formula](terminal_quadratic_response.md) gives
$$
 F_U(x)=A_U x^{d/2}\det(1+x^2 K_{+-}^*K_{+-})^{1/2},
$$
where $K_{+-}$ denotes the plus-from-minus block of the terminal skew-Hermitian propagator. Here $A_U>0$ is the product of the positive fine singular values to the one-half power times $\det_H(Q_b\Pi_0 Q_b^*)^{1/2}$, and $\Pi_0$ is the fine kernel projection. The opposite block of that propagator is $-K_{+-}^*$. The positive square root above follows from $\det(1+xK)=\det(1+x^2 K_{+-}^*K_{+-})$ for this skew block matrix $K$ and the original positive Majorana orientation. On invertible fields $A_U=p_0$.

Write $u$ for a distinct eigenvalue of $D^*D$ in $(0,1)$, $E_{u,\pm}$ for its two fine chiral eigenspaces, and $v_u=\sqrt{(1-u)/u}$. On this spectral subspace $D^{-1}-1$ is skew-Hermitian, anticommutes with chirality, and has squared absolute value $u^{-1}-1$. Its plus-from-minus part is therefore $v_u V_u$ with $V_u:E_{u,-}\to E_{u,+}$ unitary. At $u=1$ this block vanishes, and the exact kernel has already been removed. Define $L_u=Q_+V_u$ on $E_{u,-}$ and $R_u=Q_-|_{E_{u,-}}$. The terminal matrix is
$$
 K_{+-}=\sum_{\substack{0<u<1\\\mathrm{distinct\ squared\ singular\ values}}}
           v_u L_u R_u^* .
$$
On $E_{u,-}$ put $A_u=R_u^*R_u$, $B_u=L_u^*L_u$, $s_u=\operatorname{Tr}(A_u+B_u)/2$, and $w_u=\|B_u^{1/2}A_u^{1/2}\|_1$, where $\|\cdot\|_1$ is trace norm. Polar decomposition of $L_u,R_u$ on their support spaces gives $\|L_uR_u^*\|_1=w_u$. Hölder's inequality for Hilbert–Schmidt factors and the arithmetic-geometric mean give
$$
 w_u\le\sqrt{\operatorname{Tr}A_u\operatorname{Tr}B_u}\le s_u,
 \qquad
 \sum_{\substack{0<u<1\\\mathrm{distinct\ squared\ singular\ values}}}
 s_u\le(r-d)/2 .
$$
The last bound follows by summing the mutually orthogonal fine spectral projections and taking the trace of the terminal row projections into $H^\perp$. All expressions use full eigenspaces at degeneracies.

For a fixed $l>0$ retain in $K_{+-,>}$ only the summands with $xv_uw_u>l s_u$. On **every** detected field, irrespective of the smallest positive singular value,
$$
 x\|K_{+-}-K_{+-,>}\|_1\le l(r-d)/2.                                           \tag{1}
$$
This removes all frequencies with $xv_u\le l$. A smaller singular value can also be removed when its plus and minus row projections overlap weakly after transport by $V_u$. Disjoint transported supports give $w_u=0$, even if both $\operatorname{Tr}A_u$ and $\operatorname{Tr}B_u$ are positive.

The approximation to $F_U(x)$ replaces $K_{+-}$ by $K_{+-,>}$ in the same determinant, keeps $A_Ux^{d/2}$ unchanged, and is zero on undetected fields. Call it $F_{U,>}(x)$. The real function $\frac12\log(1+y^2)$ on singular values $y\ge0$ has Lipschitz constant $1/2$. The sum of the absolute changes of singular values is at most the trace norm of the change, by the [Hermitian dilation trace inequality](bulk_spectral_limit.md). Applying (1) to the rectangular terminal block proves
$$
 e^{-l(r-d)/4}F_{U,>}(x)\le F_U(x)\le e^{l(r-d)/4}F_{U,>}(x).          \tag{2}
$$
At $d=0$ the contribution of $K_{+-}-K_{+-,>}$ alone to the physically scaled first quadratic coefficient in the vacuum expectation is at most $l^2r^2/8$, since its integrand there is $x^2\|K_{+-}-K_{+-,>}\|_{\rm HS}^2/2$. Minkowski's inequality also bounds the absolute difference of the square roots of $x^2\mathbb E_{\rm vac}\|K_{+-}\|_{\rm HS}^2/2$ and its $K_{+-,>}$ counterpart by $lr/(2\sqrt2)$. These statements use the whole original normalized measure. They allow interference between the two parts. Equation (2) also retains every detected zero-mode contribution at positive strength.

### What a single quartet contributes

On an invertible field choose an orthogonal splitting of each $E_{u,-}$ into two-dimensional complex pairs preserved by the antiunitary. Transport that splitting by $V_u$ on the plus side. The compressed positive matrices $A_u,B_u$ on any one pair are $a_i1,b_i1$: a Hermitian matrix commuting with an antiunitary of square minus one has doubly degenerate eigenvalues. The pair label $i$ counts fine quartets; write $u_i$ for its squared Dirac singular value and $K_{+-,i}=L_iR_i^*$ for the corresponding terminal transfer. Unitary partial polar factors give
$$
 \|K_{+-,i}\|_1=2\sqrt{a_i b_i},\qquad
 \|K_{+-,i}\|_{\rm HS}^2=2a_i b_i,qquad
 \frac{w_i}{s_i}=\frac{2\sqrt{a_i b_i}}{a_i+b_i}\quad(a_i+b_i>0).
$$
These identities do not require either projection to be small separately. The massless orientation and quartet multiplicity give $p_0=\prod_{i\ {\rm quartets}}u_i$ (coordinates at singular value one have unit factor). In $x^2p_0\|K_{+-}\|_{\rm HS}^2/2$ the exact diagonal contribution from quartet $i$ is
$$
 x^2(1-u_i)a_i b_i\prod_{j\ne i\ {\rm quartets}}u_j .                 \tag{3}
$$
The two inverse powers of its singular value cancel exactly against its own Pfaffian factor. The coefficient of $\operatorname{Re}\operatorname{Tr}(K_{+-,i}^*K_{+-,j})$ for an unordered pair $i\ne j$ is
$$
 x^2\sqrt{u_i u_j(1-u_i)(1-u_j)}
       \prod_{k\notin\{i,j\}\ {\rm quartets}}u_k .                     \tag{4}
$$
In particular a sole quartet tending to zero retains its own diagonal term, while every term involving it and another quartet has a spare factor $\sqrt{u_i}$. Individual terms inside an accidentally multiple eigenspace can depend on the splitting; the full quadratic coefficient is intrinsic.

### An exponentially small error in the original vacuum units

Set $\eta=\beta^{-1/30}$ and $\tau=\exp(-V\beta^{-1/80})$. Count all fine quartets of singular value at most $\tau$, including zero quartets. On the event that the count is positive, compare the full nonnegative raw coefficient $x^2[x^2]F_U$ (the coefficient of degree two multiplied by its physical strength squared) with the following nonnegative density. When the count is one and $D$ is invertible, retain only (3) of that unique quartet. When the count is one and $d=4$, retain precisely $x^2 A_U$ on detected fields and zero otherwise. In all other cases set the comparison to zero. Consequently no choice of basis in a degeneracy affects the resulting density.

The integral over this event of the **absolute difference**, in the original $Z_0$ units at the running coupling, obeys for sufficiently large $N$
$$
 \frac{1}{Z_0}\int_{\{\mathrm{at\ least\ one\ quartet\ at\ or\ below}\ \tau\}}
 \big|x^2[x^2]F_U-\text{comparison density}\big|\,d\mu_\beta
 \le \exp[-V\beta^{-1/80}/2].                                        \tag{5}
$$
In particular on the set with two or more such quartets the entire physical coefficient has this bound. Gauge spectators of modulus at most one preserve it.

To prove (5), let $p_\eta=\prod_{j\ {\rm fine\ coordinates}}\max(\sigma_j,\eta)^{1/2}$, with $\sigma_j$ the fine singular values counted with multiplicity. On invertible configurations each discarded diagonal term (3) has some *other* quartet of singular value at most $\tau$. Its raw scalar factor after omitting $x^2a_i b_i$ is bounded above by $\tau^2\eta^{-4}p_\eta$: omitting the selected pair of quartets from the capped product costs at most $\eta^{-4}$. In (4), if a quartet at or below $\tau$ is $i$ or $j$, the spare square root yields the bound $\tau\eta^{-4}p_\eta$. Otherwise retain the small spectator quartet in that product, giving $\tau^2\eta^{-6}p_\eta$. In each case the coefficient $x^2$ is carried along. Summing all the remaining matrix norms costs a fixed constant times $r^2$ since $\sum_i\|K_{+-,i}\|_{\rm HS}\le\sum_i\|K_{+-,i}\|_1\le r/2$. On a detected $d=4$ field the full coefficient is exactly $x^2 A_U$; if another positive quartet is at or below $\tau$, its $u_i$ factor and the bounded zero-mode volume give $x^2 A_U\le x^2\tau^2\eta^{-4}p_\eta$. A larger kernel or undetected kernel gives zero. Thus the absolute difference on the entire event is at most $C r^2 x^2\tau\eta^{-6}p_\eta$.

On the running thermal family the [massless relative pressure proof](massless_relative_pressure.md) bounds $p_\eta\le p(1)e^{C V\beta^{-2/15}}$ on the stated fixed large energy shell by its equation (4), and supplies $Z_0\ge p(1)Z_1e^{-CV\beta^{-1/40}}$, where $Z_1$ is the pure gauge integral. Off that shell $p_\eta\le1$, and the original pure gauge tail, with the shell constant chosen as in that proof, has integral at most $e^{-V}p(1)Z_1$. It follows that $\int p_\eta\,d\mu_\beta/Z_0\le e^{C' V\beta^{-1/40}}$. Substitution proves (5), since $\beta^{-1/40}/\beta^{-1/80}\to0$. The estimate integrates over all admitted gauge links and keeps the original normalization; it does not bound the probability of the spectral event. A lone visible quartet's self term, and the intermediate band of visible positive singular values above $\tau$, still require control.
