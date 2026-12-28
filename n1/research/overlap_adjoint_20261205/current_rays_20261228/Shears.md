# Two cubic Hamiltonians give incoming images at every even count

Use the color differential $\delta$ in [the overview](README.md). Write $E_{r,h,j}$ for its color-invariant cohomology with $r$ odd letters, $h$ even letters and derivative order $j$. Write $p_i$ for differentiation with respect to $z_i$, and use the jets of
$$
 S=c_1\cdot c_2,\quad B=b\cdot b,\quad J_i=c_i\cdot b,\qquad
 C=p_2J_1-p_1J_2,\qquad c_i=p_i c .
$$
They are closed as in [Pencil](Pencil.md). Use the free graded-commutative algebra on the coefficients of $S,B,J_1,J_2$, with $C$ expanded. Let $E$ without subscripts denote evaluation. Use the odd list derivation
$$
              DS=0,\qquad DJ_i=p_i S,\qquad DB=2C .              \tag{S1}
$$
It acts by coefficient extraction and $D^2=0$. Let $\mathcal P_{r,h,j}$ be the span in $E_{r,h,j}$ of evaluated lists and $\mathcal I_{r,h,j}$ the span of evaluated variations $ED$ from $(r-1,h+1,j-2)$. All spaces with inadmissible counts are zero. We always have $\mathcal I\subseteq\mathcal P$. We make no assumption that $D$ preserves the kernel of evaluation, even modulo $\delta$-boundaries.

**Theorem.** Take $r\ge1$ and any $h\ge0$. Then
$$
  j+3<c(r+1)\quad\Longrightarrow\quad
              \mathcal P_{r,h,j}=\mathcal I_{r,h,j}.              \tag{S2}
$$
The equality holds in every derivative representation. At $j=c(r+1)-3$ the quotient $\mathcal P/\mathcal I$ is scalar. It vanishes if $h=0$ or $r+h$ is odd. Otherwise, writing $r+1=D_{b-1}+s$ as in [Minimum](Minimum.md), its dimension is at most
$$
    \dim\operatorname{Hom}_{SL_2}(W_3,\Lambda^s W_b),\qquad
                     W_b=\operatorname{Sym}^b\mathbb C^2.        \tag{S3}
$$
In particular the bound vanishes for even $b$ or even $s$. This is a restriction on where to look for an image defect. [The equality argument](Cubic.md) subsequently eliminates all these multiplicities for $b\ge5$.

For the ten-current calculation at $N=28$ the evaluated variations already span the whole 1597-dimensional first cohomology. Indeed at $h=2$ use (S2) and [Minimum](Minimum.md), and at $h=0$ every product in [the spanning set](Character.md) has a positive derivative of $S$. Replace just that factor by a derivative of a $J_i$ in (S1). The other factors are $S$ jets. The one-even-letter space is zero by [Ten plus one](TEN-ONE.md), and higher counts are excluded by cost. This conclusion concerns evaluated polynomial images. [Incoming](Incoming.md) gives a separate physical rank argument which allows an arbitrary nonzero curl normalization.

## 1. A contraction that acts on the color complex

For a homogeneous binary form $g$ of degree $m\ge2$ write $g_i=p_i g$. On the actual color coefficients define the odd operator
$$
                          K_g c=g b,\qquad K_g b=0 .              \tag{S4}
$$
There is no odd constant to vary and $g(0)=0$. This is an odd derivation. It anticommutes with $\delta$. On $c$, the contributions $g[c,b]$ and $[g b,c]$ cancel. On $b$ use $[g b,b]=0$. In particular $K_g$ sends boundaries to boundaries. It changes $(r,h,j)$ by $(-1,1,-m)$.

On the free lists the compatible operator $k_g$ is
$$
 \begin{aligned}
   k_g S&=g_1J_2-g_2J_1-g C,\\
   k_g J_i&=g_i B+\tfrac12 g p_i B,\qquad k_g B=0 .               \tag{S5}
 \end{aligned}
$$
These are identities of generating series. For example the variation of a derivative of $c$ uses the corresponding derivative of $g b$. Thus $E k_g=K_g E$ by the product rule, also for higher jets.

Put $X_g=g_1p_2-g_2p_1$. Directly on lists,
$$
                   D k_g+k_g D=L_g,                             \tag{S6}
$$
where $L_g$ is the Lie derivative along $X_g$ on scalar series $S,B$ and the one-form $J_1 dz_1+J_2 dz_2$. Indeed $Dk_gS=X_gS$, and $2k_gC=X_gB$. On $J_i$ the two terms involving $g p_i C$ cancel. What remains is
$$
 g_i C +g_1p_iJ_2-g_2p_iJ_1+(p_i g_1)J_2-(p_i g_2)J_1
           =X_g J_i+(p_i g_1)J_2-(p_i g_2)J_1 .
$$
The last two terms are essential already on zeroth coefficients of one-forms under linear coordinate changes. For $m=3$ the action on coefficients lowers jet order by one. In general it lowers it by $m-2$.

## 2. Two operators span the coefficients

Use $g=z_1^3/3,-z_2^3/3$, so the vector fields are $z_1^2p_2$ and $z_2^2p_1$. On a single scalar series the two coefficient images from order $l+1$ span order $l$ for every $l>0$. On a one-form this holds also for $l=0$.

For the dual assertion let a homogeneous scalar of degree $l$ be killed as a polynomial by both vector fields. It must be constant. For a homogeneous one-form write its coefficients as $P,Q$. Vanishing of the two Lie derivatives gives
$$
 p_2Q=p_1P=0,\qquad z_1p_2P+2Q=z_2p_1Q+2P=0 .
$$
Thus $P=a z_2^l$ and $Q=b z_1^l$. Unless $l=1$ the equations immediately give zero, including at $l=0$. At $l=1$ they give $a+2b=b+2a=0$. This proves the joint injectivity, hence the asserted span on coefficients. Each finite-degree step can be solved over the rationals.

In a list choose one occurrence of a positive-order scalar or of any one-form coefficient. Write that occurrence as a sum of the two images using its order raised by one. Apply the two operators to the corresponding entire products. The error terms differentiate some other factor, hence have strictly lower total jet order outside the chosen occurrence. Keep the raised factor distinguished and repeat. This induction can be done on the tensor product of the labeled slots and then mapped by graded multiplication. In particular repeated odd factors in an intermediate product cause no division. The two images on lists therefore span every product except possibly undifferentiated $S$ and $B$ alone.

## 3. Passing to classes

A product of the two undifferentiated scalar series alone has $j=r$ at zero jet order. For $r>2$ it vanishes in cohomology by [the ray bound](RAYS.md) since $c(r)>r$. For $r=2$ it lies outside $j+3\le c(r+1)$, and at $r=1$ there is no such product. Thus the spanning result applies modulo first boundaries in the range at issue.

For a cubic $g$ and a list $F$ at $(r,h,j+1)$, (S6) gives
$$
          [E L_g F]=[E D k_g F]+[K_g E D F] .                     \tag{S7}
$$
The brackets are first cohomology classes, that is, cohomology of the first differential $\delta$ at the indicated length. The first term is in $\mathcal I$. In the second, $ED F$ has counts $(r+1,h-1,j+3)$. When $j+3<c(r+1)$ it is a boundary by (Y1), and applying $K_g$ preserves that property. This proves (S2). The step uses (S4) on the actual polynomial complex only after performing (S6) on the lists.

When $j+2<c(r+1)$ use (S7) instead with quadratic $g$ and $F$ at $(r,h,j)$. The last term again vanishes. These three quadratic operations are the derivative $\mathfrak{sl}_2$ action on lists, with the usual possible choice of opposite action on coefficients. Thus the quotient is trivial as an $SL_2$ representation. At $j+3=c(r+1)$ the cubic error term factors through the minimum $E_{r+1,h-1,c(r+1)}$. It is zero if $h=0$, and also for odd $r+h$ by Minimum. Otherwise its span is a quotient of the tensor product of that minimum with the cubic parameter space. This follows from equivariance of the family (S4) under simultaneous changes of coordinates, allowing the dual cubic representation, which is isomorphic to $W_3$. Since the quotient is scalar, complete reducibility and Minimum give (S3). The central element $-1$ of derivative $SL_2$ acts on the exterior power by $(-1)^{bs}$ and on $W_3$ by $-1$.

## 4. Allowing an invertible even constant on the color line

There is a direct version for the whole scalar algebra. Write $c=e x(z)$, $b=e t(z)$, with one unit color $e$, $x(0)=0$ and invertible $t(0)$. Here $t$ without an argument denotes the full series. Put $s=x_1x_2$ and $a=x_1 t_2-x_2 t_1$, with subscripts for derivatives. Define
$$
             D x=s/t-(s/t)(0),\qquad D t=a/t .
$$
These rules on coefficients agree with restriction of the list variation. Indeed $a x_i=s t_i$, so $D(t x_i)=p_i s$ and $D(t^2)=2a$. Directly $Ds=0$ by cancellation of the mixed derivatives and repeated odd factors. The curl of the two $D(t x_i)$ identities gives $Da=0$. As $sa=a^2=0$, $D^2=0$. The subtraction in $Dx$ is needed because the constant odd slot is absent.

Take $K_g x=g t$, $K_g t=0$. Then $K_g s=t X_g x-g a$ and $K_g a=t X_g t$. The value of $K_g(s/t)$ at zero is zero for $m\ge2$. Consequently $D K_g+K_g D=X_g$ on the two scalar series, including the constant relation. The coefficient of $t(0)^{-1}$ is acted on by the inverse rule and $X_g$ kills it. The same induction as in §2 now applies to any monomial with a positive odd letter, for every integer even homogeneity, including Laurent powers. At $j+3<c(r+1)$ the outgoing error vanishes simply for lack of $r+1$ distinct positive indices. Thus $D$ is onto this component. One may also impose invariance under simultaneous sign change. This calculation does not use polynomial injectivity away from the minimum.

## 5. Verification

[The checker](shears.py) computes (S6) in the free coefficient basis and (S5) by expanding in three actual colors. It verifies 7,280 Cartan and square tests, 720 color replacements and the scalar and one-form ranks through order 64. Replacing the curl factor two by one fails 3,640 tests. Dropping the odd sign fails 125 color replacements. Omitting the covector term leaves rank zero instead of two at order zero. See the [recorded output](shears.txt). The proof above does not extrapolate from those finite orders.
