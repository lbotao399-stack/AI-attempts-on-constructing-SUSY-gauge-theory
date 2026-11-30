# Independent review of the open time columns and Schur bounds

Issue 149, Wilson–Majorana B08. Human operator Li Botao. Independent AI review by OpenAI Codex on `5fa9c151c661ca413c816a2f6d820f2992510ed6`. I reran the [spatial verifier](hot36_spatial_floors.cpp) on the $36^4$ quaternion buffer, SHA-256 `6accf78f11fd4186aa4b76fc030b407fb23ba8e73fd41f020b4dd7203a5e5b29`. With `OMP_NUM_THREADS=4`, the output SHA-256 was `4ad4f91f6ca09869f04b6606bc85dcb742e28c5bfdda9d51232222a81910ea33`, matching the [certificate](hot36_column_certificate.json).

**Open time calculation.** Site numbering is $t+36(x+36(y+36z))$. The offset $32=-4\pmod{36}$ aligns the final cell centers at multiples of nine. Each of its nine time slices splits into 27 disjoint $3^3$ spatial boxes. The lower interval factor of each spatial matrix uses normalized saved quaternions and the lower off-diagonal block $-R^T/2$ for a forward adjoint rotation $R$. The factor residual bounds its spectral error by the maximum absolute row sum. Clipping at zero uses positivity of every internal bond form. Multiplication by $2^{20}$ and downward truncation preserve the lower bound. [Pinned spatial interval arithmetic](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0a7f2f0cec3d253b6691744e6f7d3dd08b79dab2/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/neumann_columns.hpp)

In one $9\times3^3$ column let $f_i$ be the entire spin–color slice norm at time $i=0,\ldots,8$, and let $v_i$ be the certified spatial floor in integer units of $2^{-20}$. The temporal transport is a unitary direct sum, so its bond costs at least $(f_{i+1}-f_i)^2/2$ even across the physical seam. Only its eight internal time bonds enter. In integer units the time matrix has adjacent entries $-2^{19}$ and diagonal $v_i+2^{19}$ at the two ends, $v_i+2^{20}$ elsewhere.

Independently of the [leading-minor replay](hot36_column_certificate.py), I tested the recorded cell shift $s$ by rational elimination. Starting from $p_0=v_0+2^{19}-s$, the remaining pivots are
$$
 p_i=v_i+2^{20}-s-2^{38}/p_{i-1}\quad(1\le i\le7),\qquad
 p_8=v_8+2^{19}-s-2^{38}/p_7 .
$$
All nine pivots were positive on all 6912 columns. In each of the 256 cells, exactly one of its 27 columns failed strict positivity at $s+1$. The minimum of the 62208 spatial entries is 13311. The weakest cell is number 21, with fine center $(9,9,9,0)$ in time-first coordinates and open-column floor $25320/2^{20}=3165/131072$. Adding back the remaining nonnegative Wilson bonds transfers this floor to each full Neumann cell and to the original fine lattice.

**Every admissible blocking depth.** At the lower test mass $-1/2592$ the fine Wilson operator has Hermitian part at least $hI$, with $h=3165/131072-1/2592=252269/10616832$. For a fine or blocked Dirac matrix $D$ of Hermitian-part floor $u>0$ and the next counting-space block contraction $Q$, its lift $L=D+Q^*Q$ has the same floor. In the next Schur matrix $D'=3I-3QL^{-1}Q^*$ substitute $x=\sqrt3L^{-1}Q^*y$. Then
$$
 \operatorname{Re}\langle y,D'y\rangle
 =\operatorname{Re}\langle x,Dx\rangle+\|Qx-\sqrt3y\|^2
 \ge\frac{3u}{1+u}\|y\|^2 .
$$
Indeed $\sqrt3\|y\|\le\|x\|+\|Qx-\sqrt3y\|$ and weighted Cauchy–Schwarz gives the last coefficient. If $h_j$ is the floor after $j$ ratio-three Schur steps, then
$$
 h_0=h,\qquad h_{j+1}^{-1}=\frac{1+h_j^{-1}}{3},\qquad
 h_j=\frac{2\cdot3^jh}{2+(3^j-1)h}.
$$
Thus $D_j$ and the following lift $L_{j+1}$, whenever that lift exists, have Hermitian and singular-value floors $h_j$ and inverse-norm ceilings $1/h_j$ on **each** outgoing history. At period 36 the two physical reductions are $36\to12\to4$. For $D_1,L_2$ the floor is $756807/10869101>1/64$, and for $D_2$ it is $2270421/11625908>3/16$. This induction applies to a longer compatible lattice when it has the same starting fine bound. No outgoing-tag integration enters. [Original physical substitution](rough_fixed_input_review.md)

**Splicing and the vacuum.** For each open $9\times3^3$ column of any cubic period divisible by nine, choose any one of the 6912 archived nine-slice columns. Copy its internal spatial adjoint links, allowing independent gauge frames on each three-dimensional slice. All temporal links and all spatial links between slice boxes can be chosen freely. The slice spectra and open scalar time matrices used above still apply. If each individual $3^3$ slice is instead chosen independently from the 62208 entries, the uniform massless spatial floor $13311/2^{20}$ gives the smaller second-lift floor $3136269/85980079$ at the same test mass. These constructions also allow arbitrary fundamental center signs.

If the copied internal spatial rotations change in operator norm by at most $r$, each row of spatial site blocks changes by at most $3r$ in the sum of the block norms, since the six off-diagonal coefficients have size $1/2$. The nine-slice construction therefore retains fine floor $h-3r$. At $r=1/192$, its second-lift floor is at least $259143/10703213>1/64$. On these open tubes the original real normalized Pfaffian is strictly positive at every mass $m\ge-1/2592$. Its Dirac matrix stays invertible as the mass increases continuously to the positive large-mass orientation. [Physical charge and Pfaffian orientation](../signed_window/sign.md)

For example, fix one such template on a finite period of volume $V$, and restrict the $2V$ internal positive spatial links to their open adjoint balls of radius $r=1/192$. Every spatial box retains $54$ of these links on its 27 sites. If $\theta=\arcsin(r/2)$, the single-link Haar mass is $p=(2\theta-\sin(2\theta))/\pi$ from the two fundamental quaternion caps. At the lower test mass the normalized absolute-Pfaffian probability of this template tube is at least
$$
 p^{2V}e^{-12\beta V}\left(\frac{h-3r}{9}\right)^{6V}.
$$
Indeed the Wilson price is at most $12V$, the Pfaffian modulus is the square root of the determinant modulus on $12V$ Dirac components, and $\|D_W\|\le |4+m|+4<9$ there. In each of the four directions the forward and backward unitary shifts multiply complementary spin projectors, so their sum in that direction is unitary. This finite-volume lower bound permits exponentially small thermal mass.

The previous PR 207 comparison used full periodic time chains, and its diagonal tilings also recovered crossing spatial bonds. It already gave global bounds and perturbation tubes on recorded fields, including running-mass comparisons. Here the internal open chains survive independent column splicing and certify all final cells. At $N=36$, $12/(25\beta)=3/(25\log36)>3/100>3165/131072$ for $\beta=4\log36$, so this particular open-chain estimate does not reach the negative running endpoint on the recorded field. A typical-field gap at the prescribed stiffness and the two signed Ward endpoint signs remain open. [Prior temporal-column review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/neumann_temporal_tubes.md)

## Four-dimensional boxes at the two running masses

I reran the [four-dimensional interval verifier](hot36_four_boxes.cpp) on the same field and reproduced SHA-256 `49ce1dee48b3ab2f0c4210fd64d4ab27ef41ac145eccfee943cc8ceacd8c97da`. In units of $2^{-20}$ its 20736 internal $3^4$ box floors were

| Lower endpoint | 45055 | 49151 | 53247 | 57343 | 61439 | 65535 |
|---|---:|---:|---:|---:|---:|---:|
| Boxes | 18 | 150 | 1042 | 3131 | 5076 | 11319 |

The maximum color-index displacement is $3\cdot27+2=83$. Each positive internal link contributes $I/2$ at both endpoints, $-R/2$ at the forward off-diagonal block, and $-R^T/2$ at its transpose. The spatial and temporal local coordinates run through $3j-1,3j,3j+1$ modulo 36. In a box crossing the thermal seam multiply spinors on time slices $35,0,1$ by $+1,-1,-1$, respectively. This unitary transformation cancels the thermal sign on the $35\to0$ bonds and preserves all other internal signs. Adding a sign to a fundamental gauge lift leaves its adjoint rotation unchanged. These two operations have different actions on the spinor. I independently rebuilt the dense matrices for all 18 least-floor boxes and the box wrapping in all four coordinates. The signed and unsigned matrices agreed entrywise after the spin frame change; the smallest numerical eigenvalue in those checks was $0.04362847279351$, at box 12727.

**Independent integer improvement.** The [18-box replay](check_hot36_four_weak.py) clears the binary denominators of each saved quaternion. For an integer quaternion $(w,x,y,z)$ the normalized adjoint rotation has denominator $w^2+x^2+y^2+z^2$. The program rounds the exact entries of the $243$-dimensional shifted box matrix $2^{54}(W_C-45747\,2^{-20}I)$ to the nearest integers, giving a symmetric integer matrix $M$. It constructs a lower band factor $F$ with integer division and integer square roots. The maximum absolute row sum of $M-FF^T$, plus 122 for the input rounding of at most $243/2$ units, was $10739974498$ at box 8741. The verifier checks the integer product range before computing this residual. As $10739974498<2^{34}$, each of these 18 boxes has
$$
 W_C\succ\frac{45746}{2^{20}}I=\frac{22873}{524288}I .
$$
The other 20718 interval floors exceed this endpoint already. The replay takes the raw fine link file and the original four-dimensional floor array as its two positional arguments and checks both SHA-256 digests.

**Splicing and perturbation.** Each box can take any certified internal pattern independently, with arbitrary site gauge frames, fundamental center signs and signed permutations of the four coordinate axes. A reversed edge uses the inverse transporter. Each of these changes preserves the local spectrum by a unitary site and color transformation, after the local thermal sign is removed. All inter-box links are free. The four-dimensional estimate requires the internal time links of the chosen pattern along with its internal spatial links.

For a fixed pattern write $B$ for its vector of internal forward differences, so $W_C=B^*B/2$. Moving each internal adjoint rotation by at most $r$ in operator norm gives $\|(B'-B)x\|\le2r\|x\|$, because a site is the head of at most four internal links. The perturbed massless floor is at least $(\sqrt{22873/524288}-\sqrt2\,r)^2$ when the difference in parentheses is positive. For each compatible $N\ge36$ set $\beta=4\log N$. The first six positive terms of $4\operatorname{arctanh}(5/7)=\log36$ give
$$
 \log36>\frac{700118649520}{195755347557}>\frac{25}{7},
 \qquad \frac{12}{25\beta}<\frac{21}{625}.
$$
At radius $r=1/120$ use $\sqrt{22873/524288}>20887/100000$ and $\sqrt2<99/70$. At either running mass the Hermitian fine floor exceeds $1/191$ by at least
$$
 \left(\frac{20887}{100000}-\frac{99}{70\cdot120}\right)^2
 -\frac{21}{625}-\frac1{191}
 =\frac{618965071}{93590000000000}>0 .
$$
Consequently the second lift and first Schur have floor strictly above $1/64$ for every outgoing history in these open families. The depth recurrence and the positive fine Pfaffian argument above apply as well. The recorded fine field and the constructed families do not determine the thermal probability of this gap.
