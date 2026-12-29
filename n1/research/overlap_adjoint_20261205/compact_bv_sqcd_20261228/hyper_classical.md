# Eight supersymmetries with charged hypermultiplets

We give a common component master action for $\mathcal N=2$ gauge theory with any number of **full** hypermultiplets in unitary representations of a compact Lie group $G$. This includes SQCD and quiver bifundamentals when the representations descend to the specified global form. The proof keeps all mixed ghost polarizations. It uses the Clifford matrices of [Extended SYM](extended_clifford.md) with a color operation that need not obey Jacobi on three matter entries. A quartic term matters precisely there.

## 1. Input in the original variables

Use a positive invariant real inner product on $\mathfrak g$ and an orthogonal representation $W$ with a commuting orthogonal complex structure $J$. Write $t_a$ for its real infinitesimal matrices, $t_X$ for the linear combination with coefficients $X^a$, and define
$$
    \langle [u,v],X\rangle=(t_X u,v)_W,\qquad [X,u]=t_Xu
         \quad(u,v\in W,\ X\in\mathfrak g).                         \tag{1}
$$
Together with the Lie bracket and antisymmetry this defines a skew operation on $\mathfrak g\oplus W$ with completely alternating lower tensor. Extend it bilinearly. The adjoint action of $\mathfrak g$ is a derivation. We impose no identity on $[[u,v],w]+\text{cyclic}$ for three vectors in $W$.

Use [Regulator (7)–(8)](regulator.md) on the real matter module $\mathfrak g\oplus W$. The chiral scalars are $\varphi\in\mathfrak g_{\mathbb C}$ and $\Phi\in W_{\mathbb C}$, with conjugates on the usual contour. Set
$$
      \boxed{\quad \mathcal W(\varphi,\Phi)
          =\frac{i g}{\sqrt2}\langle\varphi,[\Phi,J\Phi]\rangle ,
                 \qquad y_\pm=g/\sqrt2 .\quad}                      \tag{2}
$$
Take $W$ to be the underlying real space of a unitary $R$ with $J$ multiplication by $i$. In the paired complex coordinates $(Q,\widetilde Q^T)$ of Regulator, $J$ acts by $i,-i$, the bilinear metric pairs the summands and the generators act by $t_R,-t_R^T$. Hence
$$
                 \mathcal W=\sqrt2\,g\,\widetilde Q\,t_R(\varphi)\,Q .
$$
A direct sum adds the separate terms. The use of anti-Hermitian generators accounts for the phase compared with Hermitian color conventions. This specifies both derivatives of the superpotential, including the $\varphi,\Phi$ mixed Hessian.

Write $\varphi=(x+i y)/\sqrt2$ and give the hyper scalar space $\mathcal H=W_{\mathbb C}$ its real metric $2\operatorname{Re}(u^\dagger v)$. Put
$$
   \mu=i[\Phi,\bar\Phi],\qquad \nu=[\Phi,J\Phi],\qquad
       \boldsymbol\mu=(\mu,\operatorname{Re}\nu,\operatorname{Im}\nu).
$$
Then the **full** positive quartic potential of Regulator is
$$
  \boxed{\quad
       \frac{g^2}2\left(
        |[x,y]|^2+\|t_x\Phi\|_{\mathcal H}^2
                +\|t_y\Phi\|_{\mathcal H}^2+|\boldsymbol\mu|^2\right) .
       \quad}                                                       \tag{3}
$$
Indeed the ordinary real moment is $i[\varphi,\bar\varphi]+\mu$ with first summand $[x,y]$. The superpotential gradients are $i g\nu/\sqrt2$ and $-i\sqrt2 g\,t_\varphi J\Phi$. In Hermitian norms,
$$
    \|t_\varphi\Phi\|^2-\|t_{\bar\varphi}\Phi\|^2
        =\Phi^\dagger t_{[\varphi,\bar\varphi]}\Phi
        =-\langle i[\varphi,\bar\varphi],\mu\rangle .
$$
Thus the cross term converts $2\|t_\varphi\Phi\|^2$ into the sum of the two norms squared. This proves (3).

Up to order and signs the three moment derivatives pair the orbit vector with its three quaternionic rotations. Specifically let $Iu=i u$, $Ku=J\bar u$, $I K u=iJ\bar u$ on $\mathcal H$. They are orthogonal skew, with $I K=-K I$. For $X\in\mathfrak g$ and variation $b$,
$$
   \left\langle d\boldsymbol\mu_\Phi[b],X\right\rangle
       =\big((I t_X\Phi,b),\,(-K t_X\Phi,b),\,(-I K t_X\Phi,b)\big)_{\mathcal H}.
                                                                    \tag{4}
$$
For the complex moment use $d\nu_X=-2(t_X J\Phi)^T b$. This also gives the normalization of the moment derivatives used in scalar volume estimates.

## 2. An auxiliary component description

First take two independent complex matter columns $\phi_2,\phi_3\in W_{\mathbb C}$, both with their full spinors, and $\phi_1=\varphi$. Use [Clifford (1)–(4)](extended_clifford.md). The color spaces of the vector and spin slots are
$$
 \begin{array}{c|c|c}
          &\mathfrak g& W\\ \hline
    B_A & A_\mu,\ X^{01},X^{23}&X^{02},X^{03},X^{12},X^{13}\\
    \Psi^a&0,1&2,3 .
 \end{array}                                                       \tag{5}
$$
Use the real contour and $X^{0j}=\phi_j/\sqrt2$ there, with complementary pairs fixed as in Clifford. In spinor units use the principal fields divided by $\sqrt2$. Set $z=(z^0,z^1,0,0)$, where each of the first two columns is a four-component commuting ghost of ghost number one. Form $D_A,F_{AB}$ by [Classical (1)](extended_classical.md) with (1) here, internal derivatives zero. The coupling is included in $D_A$ and $F_{AB}$. Write
$$
                Q B_A=T_A\Psi,\qquad
                Q\Psi=\tfrac12 t^{AB} z F_{AB} .                   \tag{6}
$$
The matrices $t^{AB}$ with vector indices are Clifford matrices, distinct from the color generators. The nonzero entries respect (5). For example the four hyper vector matrices interchange $01$ and $23$ **spin subspaces** (columns $0,1$ versus $2,3$), and the other six preserve them. Thus $V^A$ vanishes on the hyper vector slots. $M$ preserves the two spin subspaces and acts on each with its own color identity.

Give this larger system the [matter action (1)](matter_bv.md) with $\mathcal W=i\sqrt2 g\langle\varphi,[\phi_2,\phi_3]\rangle$ and the above field units. Its gradients use the alternating color tensor. The spin action is exactly $\tfrac12\langle\Psi^T,\sigma^A D_A\Psi\rangle$ as in Classical (1), by the same component multiplication. We now describe its boson term carefully. For $\phi_2=(a+i b)/\sqrt2,\ \phi_3=(c+i d)/\sqrt2$, define
$$
   \Omega(a,b,c,d)=
      \langle[a,b],[c,d]\rangle-\langle[a,c],[b,d]\rangle
                                   +\langle[a,d],[b,c]\rangle.
$$
The boson **exponent** is
$$
             -\tfrac14\langle F_{AB},F^{AB}\rangle
                                    -g^2\Omega(a,b,c,d).            \tag{7}
$$
In fact the pure hyper part of the positive potential is $g^2/2$ times
$$
      |[a,b]+[c,d]|^2+|[a,c]-[b,d]|^2+|[a,d]+[b,c]|^2 .
$$
Expanding gives the six bracket squares and $2\Omega$. The other quartics follow either from (3) with the two hyper columns or the ordinary representation identity $[t_x,t_y]=t_{[x,y]}$. The four-linear tensor $\Omega$ is alternating just by (1) and symmetry of the inner product. It may be nonzero. Omitting it would effectively impose an unwarranted Jacobi identity on matter.

## 3. Invariance and square

For $z^1=0$, (6) is exactly the first supersymmetry of Matter (2) with $z^0=\sqrt2 z_{\rm old}$. This follows by the single-column computation of [Classical section 2](extended_classical.md). It uses (1) for each pair, with no Jacobi rearrangement. In particular $\partial_{\phi_j}\mathcal W=i\sqrt2 g[\phi_k,\phi_l]$ for cyclic $j,k,l$. The matter invariance proof therefore applies to the action including (7).

A real rotation of the two spin columns $0,1$, with the same rotation of the two ghost columns and the induced exterior-square action on the six scalar coordinates, preserves (5), (6) and the spin action. Indeed it preserves $\delta_{ab}$, the four-index volume form, $E$ as the alternating pairing into the pair representation, and $\sigma_4$ in Clifford (1). The internal rotation is orthogonal in real scalar units, preserves the gauge pair and has determinant one on $a,b,c,d$ by connectedness. Thus it also preserves (7), including the alternating $\Omega$. At a right angle it takes the first ghost to the second. By linearity this proves $Q S_0=0$ for **both** columns with independent spin components. Here $S_0$ denotes the integrated exponent without soft mass.

For the square no Bianchi identity on the four hyper directions is required. The variation of the formal curvature is exactly
$$
         Q F_{AB}=T_B D_A\Psi-T_A D_B\Psi .
$$
This notation means the componentwise derivative or bracket with the correct input color in (5). Bilinearity suffices. In the same sense $D_A\Psi$ for a hyper direction reverses the color type. Consequently [Clifford (4)](extended_clifford.md) applies for each fixed $A$ before summing and gives
$$
     Q^2 B_A=-V^C F_{CA},\qquad
     Q^2\Psi=-V^A D_A\Psi-M E,\qquad E=\sigma^A D_A\Psi .           \tag{8}
$$
Here $E$ is precisely the left spinor equation of the actual action, since the correction (7) is bosonic. Only gauge-type components of $V$ occur, so the internal part of the first-order term uses an honest gauge action. This proves all mixed polarizations, which would not follow from two independent single-ghost checks.

## 4. Restriction and the master action

On every hyper pair use the involution
$$
             (u_2,u_3)\ \longmapsto\ (-J u_3,J u_2).
$$
It is a right-angle rotation of spin columns $2,3$ with its induced action on the scalar pairs, composed on hyper colors with $J$. Each operation is a symmetry of (5)–(7) and fixes the retained ghosts. For the color rotation use $[Ju,Jv]=[u,v]$ and $[X,Ju]=J[X,u]$. Thus $Q$ and $M$ preserve its fixed space. Use the isometric embeddings
$$
     (\phi_2,\phi_3)=(\Phi,J\Phi)/\sqrt2,\qquad
     (\Psi^2,\Psi^3)=(\psi,J\psi)/\sqrt2 .                          \tag{9}
$$
Here $\psi$ is the canonical hyper spinor. The pullback of the superpotential is (2). The gradient of the larger invariant holomorphic function lies in the fixed subspace there, since the involution is real orthogonal. Thus the gradient norm and the Hessian terms pull back to precisely the original ones. The same is true for the full spin equation and moment. Equations (6) and (8) restrict by (9), with the hyper velocity read by the transpose of the embedding and
$$
          M_{\rm hyp}=\iota^T(M_{23}\otimes I_W)\iota,\qquad
                       \iota\psi=(\psi,J\psi)/\sqrt2 .             \tag{10}
$$
In $M_{23}$ take the principal block on the last two columns. This operation retains the mixed $J$ terms of the tensor. It is an algebraic construction of the action, not a truncation of a larger path integral with virtual extra flavors.

Let $c$ be the odd gauge ghost, $\tau$ four odd translation ghosts, and take $s z=0,\ s\tau^\mu=V^\mu$. Write $i$ for the two internal **gauge** coordinates $01,23$. Use the covariant form
$$
 \begin{aligned}
 sA_\mu&=-g^{-1}D_\mu c+T_\mu\Psi+\tau^\nu F_{\nu\mu},\\
 sB_I&=[c,B_I]+T_I\Psi+\tau^\nu D_\nu B_I,\\
 s\Psi&=[c,\Psi]+\tfrac12 t^{AB}z F_{AB}+\tau^\nu D_\nu\Psi,\\
 sc&=c^2+g V^i B_i+g\tau^\mu T_\mu\Psi
                            -\tfrac g2\tau^\mu\tau^\nu F_{\mu\nu}.
 \end{aligned}                                                     \tag{11}
$$
All hyper output rows in (11) are read through (9). With all duals present and $\theta$ the canonical spinor antifields use
$$
 S_{\rm cl}=S_0+\sum_j(-1)^{p_j}q_j^*s q^j+
                   \tfrac12\int\theta^T M_{\rm res}\theta,\qquad
                       (S_{\rm cl},S_{\rm cl})=0,                  \tag{12}
$$
where $M_{\rm res}$ is the vector block and (10). Indeed in the ordinary translation representative $c_0=c+g\tau^\mu A_\mu$ the additional term in $s c_0$ is $g V^A B_A$ besides the gauge and ordinary translation rows. By (8) and $V^A T_A=0$ the only uncanceled square is $-M_{\rm res} E$ on spinors. The bracket with $S_0$ from the quadratic term cancels that square. The mixed bracket vanishes by $T_A M=0$, orthogonal projection through (9), gauge invariance and translation integration by parts. The cotangent change to (11) leaves the quadratic term alone. This proves (12) modulo total derivatives with [the BV signs](bv.md).

The [lattice version](hyper_lattice.md) specifies the finite weighted identity. The [component tests](check_hyper_classical.py) include a representation on which $\Omega$ does not vanish and explicitly test mixed squares on the charged hypermultiplet.
