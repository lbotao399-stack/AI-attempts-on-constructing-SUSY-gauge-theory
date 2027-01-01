# The cubic source on one link and its signed Ward identity

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the tree, frame and original density of [Ward](ward-density.md)
and the supplied $x_2$ of [the source comparison](square-source.md).
Independent review pending.

Here the variation is computed on links of the actual AP torus. We
evaluate one contribution to a common subtraction at finite spacing.
There is a cancellation of all terms linear in a covariant difference
in its translation average. We give a bound by a positive two-mark
insertion for what is left. We do not use a moduli-space ansatz.

## 1. The stencil and the choice of spin

Use fine lattice units. At the base site write $X=\lambda_{-,x}$.
For a directed neighbor $y=x+s\hat\mu$, write $Y=T_{s\mu}X$
for the field there transported to the base, including its spin sign.
Take the actual variation $V_i=g Q_{\eta_i}$ of Ward §1 with profile
$e_i$ on this stencil in the lift, $i=1,2$ the positive spin basis.
These profiles are allowed for periods at least four. They are
chosen separately around each base, with an arbitrary AP extension.
Write $U_\mu=(C\gamma_\mu)_{-+}$ and set
\[
  p_{\alpha\mu i}=\tfrac12\overline{(U_\mu)_{\alpha i}},\qquad
  D_\alpha^{(i)} X_\beta=\tfrac12\sum_{\mu,s}s p_{\alpha\mu i}Y_\beta.
\]
This normalization has
$\sum_\mu p_{\alpha\mu i}(U_\mu)_{\beta i}=\delta_{\alpha\beta}$
for each $i$. Indeed the four columns $U_\mu e_i$ are orthonormal
for the real inner product by the Euclidean Clifford relation.
They form a real orthonormal basis of $\mathbb C^2$, so the complex
frame operator is $2I$. We will also use the simpler identity
$\sum_i p_{\alpha\mu i}(U_\mu)_{\beta i}=\delta_{\alpha\beta}/2$
at fixed $\mu$ by unitarity.

Use $X_1,X_2$ as the two first jets and
$D^{(i)}_{(\alpha}X_{\beta)}$ as the three second jets, with weight
one in symmetrization. For two negative-spin rows $A,B$ with odd
entries define
\[
 F(A,B)_{\alpha\beta}=[A_{(\alpha},B_{\beta)}],\qquad
 (H,K)=-\tfrac16(H_{11}\cdot K_{22}-2H_{12}\cdot K_{12}
                              +H_{22}\cdot K_{11}),
\]
where the bracket uses the real color cross product in the given
order. $F(A,B)=F(B,A)$. The sourced cubic in this notation is
\[
 x_{2,i}(x)=(F(X,X),D^{(i)}_{(\alpha}X_{\beta)}),\qquad
 W_x=\tfrac1{2g^2}\sum_{i=1}^2 V_i x_{2,i}(x).
\]
We use ordered ordinary Majorana variables here. For a centered
insertion the degree-three term is the same in matching units.
Degree-lowering contractions, including their link derivatives,
do not saturate the $\nu=-4$ sector of this four-letter test.

## 2. Both endpoints, then both orientations

Write $A=F(X,X), B=F(Y,Y), C'=F(X,Y)$ for one edge in the base
frame. The **exact** local variation and coincident mass square are
\[
       W_x=\tfrac1{16}\sum_{\mu,s}(A,C'+B),\qquad
       M_x^2=(A,A),\qquad M_x=\sum_a X_1^a X_2^a .                   \tag{1}
\]
Indeed $V_i X=0$ since $\gamma(F)e_i$ has positive chirality.
For either direction the variation of $Y_\beta$ is
\[
 \frac{s g^2}{2}\sum_\gamma (U_\mu)_{\gamma i}
                         [X_\gamma+Y_\gamma,Y_\beta].
\]
For the backward edge use the derivative of the inverse, then
transport the generator to the base. The continuation of the spin
profile gives the same sign as the continuation of the spin field
at the displaced site before their contraction. The sign $s$ is
removed by the difference. The spin sum at fixed $\mu$ gives
$1/2$, the average gives $1/2$, and the difference and link
velocity give $1/4$. No odd derivative crosses an unpaired exterior
letter in this term. The second identity follows by contracting
the two color epsilons. The normalization gives $W_x=M_x^2$
when every transported neighbor equals the field at the base.

Take each unoriented bond once and set $\Delta=Y-X$,
$D=A-B$, $E=F(\Delta,\Delta)$. Then
\[
 \boxed{\quad
  \sum_x(M_x^2-W_x)
   =\frac1{32}\sum_{\{x,y\}}
           \big[3(D,D)+(A+B,E)\big]=:\mathcal G .\quad}              \tag{2}
\]
To verify the coefficients, $2C'=A+B-E$. In the reversed
orientation the two endpoint quadratics are interchanged with
the same transported mixed tensor, since both rows acquire the
same seam sign. The sum of the two numerators in (1) is
$(A+B,C')+2(A,B)$. Subtract this from $2(A,A)+2(B,B)$ and
divide by 16. Each site meets eight bonds. Since
$D=-F(\Delta,X+Y)$, every term on the right has two differences.
For a nonconstant base smearing the orientation weights differ
and one has to keep the imbalance term.

## 3. A positive upper bound in every minimal kernel

At fixed links write $[\,\cdot\,]_K$ for the oriented leading
Pfaffian coefficient on the negative kernel, omitting the common
positive reduced Pfaffian. Allow $2j-2$ further nonnegative mass
marks $P$ in sector $\nu=-4j$. With $M(A)=\sum_a A_1^a A_2^a$,
\[
  |[\mathcal G P]_K|
  \ \le\ \tfrac72\sum_{\{x,y\}}
       [M(\Delta)(M_x+M_y)P]_K .                                     \tag{3}
\]
The bound also holds after taking the absolute value before the
gauge integral, with the original reduced Pfaffian and positive
gauge factors. There is no lower bound on the common square in (3).

Here is the four-row estimate used in the proof. For any two
quaternionic row maps $R,T$ to the three color spinors, the absolute
coefficient of two specified rows of $R$ and two of $T$ is at most
$2[M(R)M(T)]_K$ on two quaternionic lines. Use a symplectic frame
with the unit mass Pfaffian equal to one. The modulus of the
four-by-four minor of the stack of $\sqrt{t}R,t^{-1/2}T$ is at most
\[
  \sqrt{\det_{\mathbb C}(t R^\dagger R+t^{-1}T^\dagger T)}
    =t^2 a+b+t^{-2}c
\]
by Cauchy–Binet. Here $a,c$ are the Moore determinants of the two
positive forms and $b=[M(R)M(T)]_K$ is their mixed coefficient.
For a positive definite first form, conjugate it to the identity
and diagonalize the other. Arithmetic-geometric mean gives
$b\ge2\sqrt{ac}$, also in the singular case by continuity.
Minimize over $t>0$ to prove the claim. With more than two lines
expand each positive spectator into rank-one forms. Dependent rows
contribute zero. For each independent tuple use its quaternionic
orthogonal complement, with the same nonnegative volume factor
on both sides. This reduces exactly to the four-row estimate.
Extra zero modes on the original lattice give zero by degree.

Each pairing of brackets in (2) has absolute coefficient sum at
most $4\cdot12/6=8$ before collecting exterior words, by spin
symmetrization and color contraction. Thus $(D,D)$ costs at most
$16 M(\Delta)M(X+Y)$ in the positive bound, and the other two
pairings together cost at most $16 M(\Delta)(M_x+M_y)$.
The positive-form inequality $M(X+Y)\le2(M_x+M_y)$ and monotonicity
under the remaining marks give $(3\cdot32+16)/32=7/2$. This proves
(3) without any independence assumption for zero modes at nearby sites.

## 4. Where the physical defects enter

In sector $\nu=-4$ take a current flux $J_{i,x}$ for each profile
and $R_{i,x}$ the corresponding density defect, with both the
action and the weight derivatives of Ward (2). Write
$\omega_{-1}$ for the original unnormalized-sector reading in
full vacuum units. Ward (3) and (2) above give
\[
 \sum_x\omega_{-1}\left(
    M_x^2-\frac1{2g^2}\sum_i J_{i,x}x_{2,i}(x)\right)
   =\omega_{-1}(\mathcal G)
       -\frac1{2g^2}\sum_{x,i}\int R_{i,x}x_{2,i}(x).                 \tag{4}
\]
One can subtract the same square on both sides of the comparison
inside the left-hand parentheses. In particular the sign in front
of the full defect is negative. The formula holds with arbitrary
exterior continuation of the profiles, including a fixed physical
shell outside the stencil, when the same continuation is used in
the defect. For the bare supercurrent, each vacuum product on
the left has four negative letters. Operator mixing of a tuned
source requires separate terms. A split product in place of
$M_x^2$ adds the difference of the products.

The local test in (4) and the tuned column in
[the separated comparison](square-source.md) have the same
prescribed symbol. Equating them without estimating the change
of field, the overlap and gauge terms, and the contact subtraction
would not be justified. The positive upper bound (3) involves
**adjacent** mass rows. Disjoint fixed-window estimates alone do
not bound this expression at its dimension-six normalization.

Run `python3 -I -B -W error test_np_cubic.py` for the polynomial
checks on twelve independent exterior generators, inverse links,
two spin signs and nontrivial color transport.
