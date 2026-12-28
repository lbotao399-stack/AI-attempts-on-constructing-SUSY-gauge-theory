# Classical extended SYM with gauge, translation and global supersymmetry ghosts

This gives a component master action for the $\mathcal N=4$ and $\mathcal N=2$ candidates in [Regulator](regulator.md), and relates it to the normalization of the single-ghost table. We work on flat four-space modulo integrated total derivatives. This section is classical. [The compact construction](extended_lattice.md) retains the quantum divergence and all cutoff violations.

## 1. Action and the special cubic coefficient

Use [the ten matrices (1)–(4)](extended_clifford.md) and let all fields take values in the complexified algebra of any compact Lie group with positive invariant real inner product. Extend the pairing bilinearly. Derivatives in the six internal directions vanish. Write $g$ for the gauge coupling, distinguished by its lack of tensor indices from the metric. In canonical field units use
$$
 \begin{split}
  D_A Y&=\partial_A Y+g[B_A,Y],\qquad
  F_{AB}=\partial_A B_B-\partial_B B_A+g[B_A,B_B],\\
  S_0&=\int\left(-\tfrac14\langle F_{AB},F^{AB}\rangle
           +\tfrac12\langle\Psi^T,\sigma^A D_A\Psi\rangle\right)d^4x .
 \end{split}                                                       \tag{1}
$$
The $\langle\ ,\ \rangle$ notation pairs color entries with the displayed spin and vector contractions. The fermion coordinates are Euclidean independent Grassmann entries, and $S_0$ is the **positive exponent** convention. For a direct product use the chosen invariant pairing and a common coupling, or do the calculations separately on commuting ideals.

For the three adjoints take $\Psi^0=\lambda/\sqrt2$, $\Psi^i=\psi_i/\sqrt2$ in the notation of [Matter BV (1)](matter_bv.md), and use $g A_\mu$ for the connection of that section. Then (1) has exactly its action with
$$
                 \mathcal W=i\sqrt2\,g\,
                                  \langle\phi_1,[\phi_2,\phi_3]\rangle .
                                                                    \tag{2}
$$
Here are explicit normalization checks.

* The mixed spacetime and internal curvatures give $-\sum_i\langle D_\mu\bar\phi_i,D_\mu\phi_i\rangle$. The internal term corresponds to six real columns $q_i,p_i$ with $\phi_i=(q_i+i p_i)/\sqrt2$, so the positive potential is $g^2/2$ times the sum of squares of all unordered brackets among the six columns. Equivalently it is
$$
       \tfrac{g^2}{2}\Big\|\sum_i i[\phi_i,\bar\phi_i]\Big\|^2
                +2g^2\sum_{i<j}\|[\phi_i,\phi_j]\|^2 .              \tag{3}
$$
In (3) use Hermitian norms. For a direct verification expand the real and imaginary parts of each bracket. In each pair of flavors the cross inner products cancel by invariance and Jacobi, in the form
$\langle[a,b],[c,d]\rangle-\langle[a,c],[b,d]\rangle+\langle[a,d],[b,c]\rangle=0$.
The unpaired terms $\|[q_i,p_i]\|^2$ are the diagonal terms of the first square. The first sum in (3) is the real moment in the adjoint representation, and the second is $\|\mathcal W'\|^2$.
* In the positive spin block $g\sigma^I\operatorname{ad} X_I$ the $0i$ entry is $-i\sqrt2 g\, C P_+\operatorname{ad}_{\bar\phi_i}$, and the $jk$ entry for cyclic $i,j,k$ is $-i\sqrt2 g\, C P_+\operatorname{ad}_{\phi_i}$. The negative chiral block has the conjugate coefficient and $P_-$. In fact the internal part of (1) of Clifford raises the six coordinates by $2*$ and contributes $-2iX_{ab}$ on the positive chirality. Since $(\bar\phi^T t_a)_b=-(\operatorname{ad}_{\bar\phi})_{ab}$ for the real adjoint, the first entry is the canonical gauge Yukawa. The second is exactly the Hessian of (2) with the prefactor $1/2$ for the full symmetric mass form. This fixes the phase in the chosen basis.

## 2. Classical square

The extended odd derivation with commuting ghost $z$ is
$$
                Q B_A=T_A\Psi,\qquad
                Q\Psi=\tfrac12 t^{AB}z F_{AB}.                     \tag{4}
$$
It acts by the graded product rule and is gauge equivariant. For the first ghost $z^0=\zeta$ alone, $Q\phi_i=-i\sqrt2\,\zeta^TC P_+\Psi^i$ and its conjugate row uses $i\sqrt2$ and $P_-$. The spacetime curvature in $Q\Psi^0$ gives $\gamma(F)\zeta$, and the internal contribution is $g\Gamma\zeta\sum_i[\phi_i,\bar\phi_i]$. In the positive projection of $Q\Psi^i$ the derivative and internal terms are $-i\sqrt2 P_+\gamma_\mu\zeta\,D_\mu\phi_i$ and $-2g P_+\zeta[\bar\phi_j,\bar\phi_k]$ for cyclic $i,j,k$. The negative projection interchanges the complex fields and the sign of $i$. These follow by multiplying the blocks of Clifford (1). They give exactly Matter BV (2) at $\zeta=\sqrt2 z_{\rm old}$ and (2) above. Thus this embedding fixes the relative coefficient of the old and new spinors as well.

The variation of the boson exponent is $-\langle F^{AB},T_B D_A\Psi\rangle$. On the fermion side the term varying $\Psi$ is $\langle Q\Psi,\sigma^A D_A\Psi\rangle$, using the graded integration by parts of the symmetric spin matrix. The Clifford identity gives
$$
       \tfrac12 F_{BC}(t^{BC})^T\sigma^A
           = F^{AB}\sigma_B
              -\tfrac12 F_{BC}\sigma^{[B}\widetilde\sigma^{C}\sigma^{A]} ,
$$
with normalized antisymmetrization. The first term cancels the boson contribution. The last integrates to zero by $D_{[A}F_{BC]}=0$. Internal integration by parts is invariance of the color pairing. The remaining cubic in $\Psi$ has the totally antisymmetric structure tensor contracted with three odd fields, hence only the symmetric sum in their three spin slots contributes. It vanishes by Clifford (3). This proves $Q S_0=0$ without setting any field equation to zero.

Using $Q F_{AB}=T_B D_A\Psi-T_A D_B\Psi$ and Clifford (4) gives
$$
       Q^2 B_A=-V^C F_{CA},\qquad
       Q^2\Psi=-V^A D_A\Psi-M E,\qquad
                          E=\sigma^A D_A\Psi .                     \tag{5}
$$
$E$ is the left spinor derivative of the exponent. The internal vector $V^I$ acts only by a gauge transformation. It is essential on the elementary fields. The polynomial $M$ of Clifford (2) is the contact also for mixed pairs of supercharges.

## 3. Ordinary translation representative

For $g>0$ let $c_0$ be the odd gauge ghost, $\tau^\mu$ the four odd translations, and $z$ the constant commuting spinor of ghost number one. Put
$$
 \begin{aligned}
   sB_A &=-g^{-1}D_A c_0+T_A\Psi+\tau^\mu\partial_\mu B_A,\\
   s\Psi&=[c_0,\Psi]+\tfrac12t^{AB}zF_{AB}
                                             +\tau^\mu\partial_\mu\Psi,\\
   s\tau^\mu&=V^\mu,\qquad s z=0,\qquad
   s c_0=c_0^2+\tau^\mu\partial_\mu c_0+g V^A B_A .
 \end{aligned}                                                     \tag{6}
$$
Odd squares denote the half graded bracket. Gauge invariance and (4) give $sS_0=0$. Equivariance cancels all mixed gauge variations on physical variables. The last term of $sc_0$ cancels $D_A(V^C B_C)$ in $-V^C F_{CA}$ and the gauge action in $-V^A D_A\Psi$. The translation term from $s\tau$ cancels the remaining spacetime derivatives. In $s^2 c_0$ the gauge terms and derivatives cancel, leaving $g V^A T_A\Psi=0$. Thus
$$
                    s^2\Psi=-M E,\qquad s^2=0
                                 \text{ on all other generators}.  \tag{7}
$$
One can verify the abelian limit by using $c_0=g c_{\rm ab}$ and taking brackets with zero structure constants. The inhomogeneous gauge law then reads $sA_\mu=-\partial_\mu c_{\rm ab}+\cdots$, $s c_{\rm ab}=\tau\partial c_{\rm ab}+V^A B_A$.

Let $\theta$ denote the even spinor antifields, and use the canonical derivative conventions of [BV (1)](bv.md). The master action is
$$
 \begin{split}
   S_{\rm cl}&=S_0+S_1+S_2,\qquad
   S_1=\sum_i(-1)^{p_i}q_i^*s q^i,\qquad
   S_2=\tfrac12\int\langle\theta^T,M(z)\theta\rangle\,d^4x,\\
                    &\hspace{30mm}(S_{\rm cl},S_{\rm cl})=0 .       \tag{8}
 \end{split}
$$
The sum includes integrated field and gauge rows and the finite global ghost rows with their own antifields. The term $(S_0,S_2)=-\int\theta^TM E$ cancels the linear antifield from $(S_1,S_1)/2$ by (7). In $(S_1,S_2)$ the derivative of $Q B$ gives $T_A M=0$. Gauge terms cancel by color invariance, spacetime translations integrate to zero, $Q\Psi$ is independent of $\Psi$, and $s z=0$. The remaining brackets vanish by the form of $S_2$ and invariance of $S_0$. This proves (8). It is a classical equation in local functionals, with no functional trace assumed in four-space.

## 4. A representative suitable for compact links

Change the gauge ghost by $c_0=c+g\tau^\mu B_\mu$ with the corresponding cotangent lift. Now
$$
 \begin{aligned}
    s B_A&=-g^{-1}D_A c+T_A\Psi+\tau^\mu F_{\mu A},\\
    s\Psi&=[c,\Psi]+\tfrac12t^{AB}z F_{AB}+\tau^\mu D_\mu\Psi,\\
    s c&=c^2+g V^I X_I+g\tau^\mu T_\mu\Psi
                               -\tfrac g2\tau^\mu\tau^\nu F_{\mu\nu}.
 \end{aligned}                                                     \tag{9}
$$
This follows from $s(\tau B)=V^\mu B_\mu-\tau sB$, retaining the commutator in $c_0^2$. In particular the sign of the two-translation term is negative. The change involves no $\Psi$ so $S_2$ is unchanged. The same (7)–(8) hold. For one global ghost alone the $V^I$ term vanishes, but the two terms containing $\tau$ still complete the covariant commutators. The shorter gauge law used to **record** those commutators in [BV (6)](bv.md) is another source choice. Here we include their compensating gauge rotation.

To obtain $\mathcal N=2$ retain only $\Psi^0,\Psi^1$, the two corresponding ghost columns, $X^{01},X^{23}$ and the vector field. All complementary fields can be set to zero. The mixed rows in (4) vanish on that locus, and $M$ has no off-block entries for these ghosts. This follows from (1) of Clifford by the two complementary pairs $01,23$ or by [the coefficient check](check_extended_abelian.py). The gauge law (9) retains the internal bilinear in those two components. The light superpotential is zero and (3) reduces to the one-adjoint moment square. This gives the corresponding classical master action with eight commuting ghost components. A single column with all scalars removed gives the pure $\mathcal N=1$ example.

See [the cubic and ghost checks](check_extended_classical.py) and [the compact finite action](extended_lattice.md).
