# Counting the dominant branches of massless hypermultiplet SQCD

Use [Hyper slices](hyper_slices.md) with $K$ there denoted by $G$ here, $E=\mathcal H$ as in [Hyper classical](hyper_classical.md). The dimension $m$ in that estimate is for **real** scalar variables modulo the compact group. It counts both the Higgs and Coulomb coordinates. It can be computed by a finite list of stabilizer tests without solving for every orbit. The [small-mass result](hyper_mass.md) will give the pole exponent $m/2$.

## 1. A test for every representation

For a connected subtorus $T'\subset G^0$ write $\mathfrak h=\operatorname{Lie}T'$, $h=\dim\mathfrak h$, $K=Z_G(T')$, $d_K=\dim K$ and $E_0=E^{T'}$. Include $T'=1$. Test whether there is $u\in E_0$ with
$$
        \boldsymbol\mu(u)=0,\qquad
                  \ker_{\mathfrak k}(\xi\mapsto\xi u)=\mathfrak h . \tag{1}
$$
The moment on $E_0$ takes values in $\mathfrak k$ by equivariance and has zero $\mathfrak h$ component. Thus this is precisely the test of full infinitesimal breaking for $K/T'$ on the zero set of the restricted moment. It uses only quadratic equations and a nonzero minor. Set
$$
  b(T')=\frac{\dim_{\mathbb R} E_0}{4}-(d_K-h),\qquad
    \boxed{\qquad m=\max_{\text{passing }T'} \big(2h+4b(T')\big).\qquad}       \tag{2}
$$
One need test only the identity components of simultaneous weight kernels in a fixed maximal torus of $G^0$, including an empty collection of weights. Indeed place $T'$ in this torus. Any torus generator killing the nonzero weight components of $u$ lies in its $\mathfrak k$ stabilizer, which by (1) is $\mathfrak h$. Conversely $T'$ kills them all. These are finitely many possibilities, including for exceptional groups or products with centers. A maximal torus always passes using $u=0$. A finite action outside $G^0$ changes the quotient and possibly the residual gauge integral but not the dimension.

To prove the formula, take a passing $T'$ and a generic pair $x,y\in\mathfrak h$, meaning that their common centralizer is $K$ and their common kernel on $E$ is $E_0$. One may choose $x$ whose one-parameter subgroup is dense in $T'$, or use the finite root and weight conditions for the Lie-algebra and module assertions. On the Coulomb slice of [Hyper slices section 4A](hyper_slices.md) the remaining gauge algebra is $\mathfrak k$. If $T'$ is trivial this step is empty. The hyper slice there with broken rank $d_K-h$ has three moment normals per broken direction and removes one orbit coordinate per direction, leaving a quaternionic space of dimension $b(T')$. The remaining algebra $\mathfrak h$ is central in $\mathfrak k$ and acts trivially on $E_0$. Thus all remaining equations vanish. In particular $b(T')\ge0$. The local quotient has two real vector scalars per abelian generator and four real components per remaining hypermultiplet. Exceptional finite stabilizers are removed on a full surface measure open set as in Hyper slices. This proves the lower bound.

Conversely let $(x,y,u)$ be regular. Its stabilizer algebra $\mathfrak h$ contains $x,y$ and lies in $\mathfrak k_0=Z_{\mathfrak g}(x,y)$. It is abelian: varying $x$ to $x+\epsilon\xi$ with any $\xi\in\mathfrak h$ keeps a zero. On the orbit slice the direction $(\xi,0,0)$ is orthogonal to the old orbit since $[\xi,x]=0$. The stabilizer acts trivially on this quotient tangent at a regular point. This implies $[\mathfrak h,\xi]=0$. The same argument shows that the full stabilizer $H$ acts trivially on $\mathfrak h$. Consequently $T'=H^0$ is central in $H$. Even for exceptional finite actions the abelian conclusion for the algebra uses only infinitesimal regularity.

Now $u\in E_0$ and every element of $K$ fixing $u$ fixes the pair too, so (1) holds. Move the pair a small amount within $\mathfrak h^2$ to a generic one, keeping the same $u$. This is still a zero. Its local quotient dimension is (2) for this $T'$, and regularity keeps that dimension constant. This proves the upper bound. It also shows that it suffices to use the displayed generic vector slices for integrals on the regular parts: at every regular point there is a local slice with fixed stabilizer and $x,y$ variable in its algebra after fixing the frame. The excluded Lie centralizer and weight degeneracies have positive codimension there, unless identically absent. More explicitly, after using the original stabilizer slice all points are fixed by that stabilizer and have exactly its algebra. Their two vector entries belong to that algebra. Since arbitrary displacements of $x,y$ inside it preserve the zero and are independent modulo the orbit, the projection to these two entries is a submersion in the slice. This justifies exclusion with the ordinary quotient volume.

## 2. Defining pairs

Take $f$ full defining hypermultiplets and use $Q,P=\widetilde Q^\dagger$ as $N$ by $f$ complex matrices. Define
$$
             p=\dim_{\mathbb C}\operatorname{span}(Q,P)
$$
using their columns together. For $U(N)$ the moment equations are
$$
                    Q Q^\dagger=P P^\dagger,\qquad QP^\dagger=0 .  \tag{3}
$$
For $SU(N)$ take the traceless parts. These equations follow by pairing the real and holomorphic moments of Hyper classical with the defining generators. If $p<N$, the traceless equations force the full matrices in (3) to agree or vanish as indicated: a scalar identity supported on a proper subspace is zero. By the first equality both images coincide and the two ranks are $p$. By the second, their row spaces are orthogonal in $\mathbb C^f$. Thus $2p\le f$. Conversely such solutions exist at each such rank, by taking isometric row frames in disjoint flavor subspaces, with identical nonzero singular values. The same reasoning for $U(N)$ holds also at $p=N$.

The stabilizer of the hyper entries alone is $U(N-p)$ or $SU(N-p)$ acting on the orthogonal complement. A generic commuting pair in it leaves its maximal torus. Indeed $x,y$ lie in this smaller algebra and the full stabilizer is their centralizer inside the hyper stabilizer. Infinitesimal regularity requires that centralizer to be abelian. For $U(N)$ the torus fixes just the first $p$ color directions and has rank $N-p$, and the effective centralizer acting on those $p$ directions has dimension $p^2$. Therefore
$$
 \begin{array}{ll}
 U(N):& m_p=2(N-p)+4p(f-p),\qquad
                  0\le p\le\min(N,\lfloor f/2\rfloor).
 \end{array}                                                       \tag{4}
$$
All these cases pass (1). When $p=N$ the torus is trivial and the same formula holds. The maximum is at the largest indicated $p$ since $m_{p+1}-m_p=4(f-2p)-6$ is strictly positive for each allowed next step.

For $SU(N)$, $N\ge2$, when $N-p\ge2$ the torus has rank $N-p-1$ with no additional fixed colors, and the effective centralizer on the fixed space again has dimension $p^2$. One diagonal direction on the complementary colors compensates the trace. Thus the list is
$$
 \begin{array}{ll}
 SU(N):&
 m_p=2(N-p-1)+4p(f-p),\quad
                 0\le p\le\min(N-2,\lfloor f/2\rfloor),\\
      &m_{\rm B}=4(N f-N^2+1)\qquad (f\ge N).
 \end{array}                                                       \tag{5}
$$
The second line is the fully broken, often called baryonic, branch. To see exactly when it occurs, $p=N-1$ would require $f\ge2N-2\ge N$. For $p=N$ and $f<N$, neither matrix can have full rank. The difference of their positive Gram matrices cannot be a nonzero scalar identity, since it would force one to be strictly positive. Their equal Gram matrices would have identical proper image, contrary to $p=N$. At $f\ge N$ a full isometric $Q$ with $P=0$ solves the traceless equations and breaks the whole group. Its quotient dimension is (2) with $T'=1$. Any rank $N-1$ full-breaking point has that same local dimension. The first list in (5) is strictly increasing as in (4). Comparing its last value to $m_{\rm B}$ gives
$$
 \begin{split}
     f<2N-2 &: \quad m=m_{\lfloor f/2\rfloor},\\
     f\ge 2N-2 &: \quad m=m_{\rm B}.
 \end{split}                                                       \tag{6}
$$
For the first case where $m_{\rm B}$ exists put $d=N-\lfloor f/2\rfloor\ge2$. The difference $m_{\rm B}-m_p$ at the last $p$ is $4d(f-N-p)+6-2d<0$. In the second case at $p=N-2$ it is $8(f-2N+2)+2>0$. In particular there is no tie in the leading dimensions of these lists.

For example the dominant $SU(3)$ dimensions at $f=0,1,2,3,4,5,6$ are $4,4,6,10,16,28,40$. With three flavors the fully broken branch exists but has real dimension four. It does not give the leading pole. With four flavors the fully broken branch wins by two real dimensions. This is a statement about the finite unpinned soft regulator and its measure. It is separate from a choice of physical vacuum in an infinite-volume theory.

The [branch checks](check_hyper_branches.py) compare the dimensions to the orbit and normal ranks on actual flat configurations.
