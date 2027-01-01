# A positive charged contact from the original odd link variation

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the regulator, orientations and tree of [the Ward calculation](ward-density.md).
Independent review pending.

We compute an ordered double Ward contact in a channel with four gluino
zero modes. On every admitted gauge configuration its compression to those
modes has a **uniformly positive lower bound** relative to the scalar
mass mark. The argument also works on the higher minimal kernels.
This gives control of a contact coefficient *relative to* an undetermined
sector weight.

## 1. The observable

Use even periods at least four, the positive Majorana exponent, bare $g>0$,
four antiperiodic spin directions and periodic gauge links. Use
[the clover, (1), (11), (19)](../overlap_adjoint_20261205/ward20_current_and_defect.md)
and the [literal spin frame](../overlap_adjoint_20261205/measure_and_chiral.md).
Let $a=e_1,b=e_2$ span positive spin, in this order. At site $y$ write
\[
 V_{b,y}=gQ_{b\delta_y},\qquad
 J_{a,y}=-\sum_{x,\mu}(\partial_\mu^c(a\delta_y))_x^T C S_\mu(x),
 \qquad
 L_y=-\frac{V_{b,y}J_{a,y}-V_{a,y}J_{b,y}}{6g^2}.                 \tag{1}
\]
The delta is the Kronecker delta with the spin continuation. The contact
in (1) is the antisymmetric spin projection of the second term of
[the ordered product (4)](ward-density.md). It is **not** the anticommutator
of identical-chirality physical charges. In particular the symmetric sum
in the latter cancels this projection. The link velocity and the current
are the original ones. We do not vary the clover by a fitted auxiliary
vector field.

Put $L(f)=\sum_y f_y L_y$ and
$M(f)=\tfrac12\sum_x f_x\lambda_x^T C P_-\lambda_x$.
For any matrix $A$ on negative spin, write
$M_A=\lambda_-^T C_- A\lambda_-/2$, where
$C_-=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
Use the antisymmetric part of $C_- A$ to specify the matrix uniquely.
Let $K=\ker D\cap P_-$, $\Pi$ its orthogonal projection. Matrix order below
is on $K$, including cases where there are also positive zero modes.

**Theorem.** $L(1)=M_A$ with $A$ Hermitian quaternionic, and
\[
 \left(1-\frac{1-1/\sqrt2}{4}-\frac1{60}\right)\Pi
 \ \le\ \Pi A\Pi\ \le\ (1+1/60)\Pi .                              \tag{2}
\]
In particular the lower constant exceeds $0.91$.
For $k=-j$, $j\ge1$, use the undivided coefficient in the sector $\nu=-4j$.
In an ordered product of $2j$ negative mass marks one may replace any $r$
marks of profile one by $L(1)$. With the remaining profiles nonnegative,
the resulting coefficient lies between the original coefficient multiplied
by the lower and upper constants of (2) to the power $r$. This holds
before gauge integration and after integration in the original vacuum units.

## 2. The clover derivative, including both sides of a plaquette

Work on the cover, retaining the spin signs. Write $s,t=\pm1$ and
$y=x+s\hat\mu$. For $\sigma\ne\mu$ use the loop $P=P_{st}$ at $x$
with successive directions $s\mu,t\sigma,-s\mu,-t\sigma$.
Then $F_{\mu\sigma}=\sum_{s,t}st(P_{st}-P_{st}^{-1})/8$.
Use $R=\operatorname{Ad}U_{s\mu}(x)$, transport from $y$ to $x$.
For a spinor $b$ set $\ell_\tau^c=\lambda_y^{cT}C\gamma_\tau b$
in the local lift. The two edges incident at $y$ contribute
\[
 V_{b,y}P=\tfrac{g^2}2 R(s\ell_\mu+t\ell_\sigma)\,P ,
\]
where the color vector multiplying $P$ is read in generators $T_c$.
Indeed the first edge receives a right tangent and the second a left
tangent at $y$. Reversing an edge negates its tangent. The other two
edges miss $y$. Here and below this computation uses a profile of value
$b$ at the chosen lift of $y$. Simultaneously changing that lift in the
two profiles leaves (1) invariant.

Write $D_P Z=(ZP+P^{-1}Z)/2$. Thus the derivative of the clover from
this loop is $g^2 st D_P R(s\ell_\mu+t\ell_\sigma)/8$.
In $J_{a,y}$ the factor from the difference is $-s/2$ and
$\gamma^{\mu\sigma}\gamma_\mu=-\gamma_\sigma$. The variation of $\lambda$
gives zero (the shifted site is distinct). With the odd row on the left,
the contribution to $V_{b,y}J_{a,y}$ is consequently
\[
 \frac{g^2}{16}
 \big[D_P R(\ell_\sigma+st\ell_\mu)\big]^c
       a^TC\gamma_\sigma\lambda_x^c .                              \tag{3}
\]
All $x,\mu,s,\sigma,t$ are summed for the uniform profile. The two
orientations transverse to the displacement are both needed.

The spin matrix of the half difference in (3) for term $\ell_\tau$ is
\[
 B_{\tau\sigma}=\tfrac12
 \left((C\gamma_\tau b)(a^TC\gamma_\sigma)
       -(C\gamma_\tau a)(b^TC\gamma_\sigma)\right)\big|_{-,-}.
\]
Each $C\gamma_\tau$ is symmetric. Its minus-plus block $U_\tau$ is
unitary and preserves the two-dimensional symplectic form. In fact
$\gamma_\tau$ intertwines the two spin quaternionic structures and
$C_-$ itself is symplectic. Hence
$B_{\tau\sigma}=-U_\tau C_- U_\sigma^T/2$, of norm $1/2$, and
$B_{\sigma\sigma}=-C_-/2$. All these matrices are quaternionic.
This fixes the minus sign in (1).

## 3. A small perturbation of the covariant neighbor average

Replace $D_P$ by the identity in (3). The two $st$ terms cancel on summing
$t$. The three transverse directions give identical terms. Using
$R^{-1}=R^T$, the resulting $L(1)$ is exactly
\[
 M_{A_0},\qquad A_0=\tfrac18\sum_{\mu}(T_\mu+T_\mu^\dagger)
                   =1-W/4,\qquad W=\sum_\mu(1-\operatorname{Re} T_\mu).
\]
Here $T_\mu$ is the full adjoint spin shift, with the seams. For example,
the coefficient of the ordered $\lambda_y^T C_- R^T\lambda_x$ per
directed neighbor in $L(1)$ is $1/16$.

The fundamental [collar bound](../overlap_adjoint_20261205/gauge_weight.md)
gives $\|D_P-1\|\le\epsilon=1/120$. This follows by the triangle inequality
in the Hilbert–Schmidt color norm, which is proportional to the Euclidean
generator norm. Each fixed direction, orientation and transverse side is
a shift times a bounded multiplication, including at a seam. The error
in $A$ has norm at most
\[
 2\cdot\frac1{3\cdot16}\cdot(4\cdot2\cdot3\cdot2)
                         \cdot 2\cdot\tfrac12\,\epsilon=2\epsilon.  \tag{4}
\]
The initial two restores the $1/2$ in $M_A$. Antisymmetrization of the
coefficient matrix cannot increase this norm. All color matrices are real.
Thus $A$ commutes with $C_-$ followed by conjugation, and
$A^TC_-=C_-A$ by antisymmetrization. Together these give $A^\dagger=A$.

Now $H=\Gamma H_0$, with $H_0=W-1$ plus the anti-Hermitian difference
term. For any $\psi\in\ker D$,
$\operatorname{sign}(H)\psi=-\Gamma\psi$. Therefore
\[
 \langle\psi,(W-1)\psi\rangle
 =\operatorname{Re}\langle\Gamma\psi,H\psi\rangle
 =-\langle\psi,|H|\psi\rangle\le-2^{-1/2}\|\psi\|^2 .
\]
The inequality uses the actual Wilson gap $H^2\ge1/2$. Since $W\ge0$,
this and (4) prove (2). There is no smooth instanton approximation.

## 4. Saturation

At $\nu=-4j$ more than $4j$ zero modes give zero with $2j$ bilinears.
Otherwise all modes are negative and $K$ has quaternionic dimension $2j$.
Polarizing the kernel Pfaffian as in
[the index tower §8](../overlap_adjoint_20261205/overlap_np_index_four_minimal_kernel_dec26.md)
gives the mixed coefficient of the Moore determinant of the compressed
matrices, multiplied by the positive reduced Pfaffian. This argument works
for our offsite $A$ because only the restriction of the alternating form
to the kernel occurs and the compression remains Hermitian quaternionic.
Its sign is fixed by the positive uniform mass coefficient. All lower
contractions have insufficient degree.

For clarity, the mixed coefficient of positive semidefinite quaternionic
matrices is nonnegative. Expand each into positive rank-one terms.
For one column from each slot, the matrix of columns $V$ gives
$V\operatorname{diag}(t_i)V^\dagger$. If singular the determinant vanishes.
Otherwise its Moore determinant is $\det_{\mathbb H}(V V^\dagger)\prod_i t_i$
by the complex determinant square and the positive sign for $t_i>0$.
Multilinearity now gives monotonicity one slot at a time. This proves
the claimed powers, with no cancellation between gauge configurations.

Thus in the signed unit channel, with $M(h)$ for any nonnegative profile,
the ratio of the two integrated insertions $L(1)M(h)$ and $M(1)M(h)$
lies in (2) whenever the denominator is positive. The cited minimal-kernel
existence result supplies strict positivity on sufficiently fine lattices
for fixed smooth nonzero $h$. In this statement the denominator of the
**functional** remains $Z_0$ throughout.

This is a coefficient of the bare ordered Ward contact. The total
supersymmetry variation contains other terms, including the defect (2) of
[the density calculation](ward-density.md). Also $M(1)M(h)$ includes
the coincidence region. No lower bound in physical vacuum units, no
renormalized coincidence prescription, and no value of the first physical
differential follow from (2) alone.

## 5. An eight-mode check with the four spin seams

Take an even side $n$ and identity links except for the wrap links
$i\sigma_3$ on every axis. All plaquettes are identity. The adjoint
transport of colors one and two cancels each spin seam, so these colors
have periodic momenta while color three has antiperiodic momenta. The
Wilson symbol has overlap zero just at zero momentum. There are eight
complex zero modes, four of each chirality. In a real orthonormal basis
they are constant on the first two colors with amplitude $1/\sqrt{n^4}$.
The restriction of $C$ is $C_{\rm spin}\otimes 1_2$ with Pfaffian one.
This is a zero-index test, separate from the sector of §4.

Write $A_y=(V_{b,y}J_{a,y}-V_{a,y}J_{b,y})/2$. On the kernel,
$A_y=-3g^2 M(\delta_y)$ for $n\ge4$ by translation and §3.
At $n=2$ the two lifts of the displaced neighbor coincide on the torus.
Both terms of the central difference have equal sign after the spin
continuation. Both corresponding sides of the clover see the variation.
Thus (3) acquires an overall factor two after summation compared with
counting only the matched neighbor on each side. Equivalently enumerate
the four cyclic clover paths in the lifted flat frame with each oriented
edge contributing $s(\eta(z)+\eta(z+s\hat\tau))/2$ in units of $g^2$.
The two spin profiles carry all four seam signs. The factor from the
plaquette minus its inverse is $1/4$ and the wedge of the two spin rows
is $-1$ on the transverse edges and zero on the others.

At a fixed site insert $A_y M_+(\delta_y)^2 M(\delta_y)$, where $M_+$
uses $C P_+$. Exactly the top kernel degree survives. Since the two
squares of the mass marks give the factor $2!2!$, the undivided
fermionic integral equals
\[
 \frac{g^2 p_{\rm red}}{(n^4)^4}
 \begin{cases}-24& n=2,\\-12& n\ge4 .\end{cases}
\]
Here $p_{\rm red}>0$ is the coefficient of $m^4$ in the mass Pfaffian.
Although the clover current itself vanishes on this background, the
ordered contact survives saturation. [Exact checks](test_np_ward.py)
enumerate the paths on sides 2, 4 and 6, the spin wedges, top word,
interior odd primitive and tagged matrix subtraction. They do not sample
gauge probabilities.
