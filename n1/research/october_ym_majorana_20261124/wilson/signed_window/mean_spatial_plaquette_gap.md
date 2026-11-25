# Integrated three-plaquette bound on the Wilson parity mass interval

Write $D=D_*(\beta)$ for the original one-link adjoint cap density in the [five-mode calculation](five_mode_link_window.md). At an interior site $x$ let $s_x$ be the least singular value of the stack of its three forward spatial plaquette rotations minus identity. Suppose that, conditionally on the exterior of their three private links in the positive forced-box Pfaffian law, the estimate
$$
       \mathbb P(Ds_x^2\le t\mid\mathrm{exterior})\le A t^2
                   \quad(t\ge0)                                             \tag{1}
$$
holds with a fixed constant $A>0$. The [two-cap estimate](joint_spatial_plaquette_caps.md) gives $A=27/32$. The same theorem below holds with each sharper constant proved for this conditional law. Let $a=1/\sqrt A$. For the original even and odd ground transfer eigenvalues $\Lambda_+(m),\Lambda_-(m)$, if $\beta=4\log N/K$ at fixed $K>0$, then at all sufficiently large $N$
$$
 \log\frac{\Lambda_+(m)}{\Lambda_-(m)}
        \ge c_K D^{-11/10},\qquad
  -\frac{a}{48D}+C_KD^{-11/10}\le m\le0.                                  \tag{2}
$$
Here $C_K$ can be increased arbitrarily and $c_K>0$ is independent of $N,m$. For the constant $27/32$ this already gives every fixed $m=-b/\beta$ with $0\le b<\sqrt6/(108\cdot1350 e)$; a fixed strict margin gives a lower gap of order $1/\beta$. All energy gaps in (2) are in fine time units. At fixed physical side $\ell$ multiply by $N/\ell$.

**Conditional curvature.** Truncate at the end of the nontrivial range of (1), setting $Y_x=\min(a,Ds_x^2)$. At every admissible exterior
$$
 \mathbb E[Y_x\mid\mathrm{exterior}]
     =\int_0^a\mathbb P(Ds_x^2>t\mid\mathrm{exterior})\,dt
     \ge\int_0^a(1-At^2)\,dt=2a/3 .
$$
For a family of disjoint test cubes, successive conditioning gives the usual bounded-variable lower deviation estimate with this mean bound: the probability that $q$ interior sites in one parity class have average below $2a/3-z$ is at most $\exp(-2qz^2/a^2)$ for $z>0$. Indeed the conditional exponential moment of the negative of each centered variable is at most $\exp(\lambda^2a^2/8)$ by the bounded-variable exponential inequality; the other factors are measurable outside its private edges. No independence of spatial links is needed.

**Low-energy box.** Set $z=B D^{-1/10}$ with $B>0$ fixed below in terms of $K$. Choose $d=(2a/3-4z)/(32D)$ and $L=\lfloor c z/\sqrt d\rfloor$, with $c>0$ fixed sufficiently small in terms of $a$. Partition into boxes with sides from $L$ to $2L$ as in the [spatial Neumann estimate](spatial_slice_neumann_gap.md). If a box of volume $v$ has a normalized vector of energy at most $d$, the norm $f$ of its components satisfies $\sum_{x\in B}(f_x-\bar f)^2\le2L^2d$, and the curvature inequality gives $\sum_{x\;\mathrm{interior}}s_x^2 f_x^2\le32d$. Since $f$ is nonnegative of unit norm, $\|f-v^{-1/2}\|_2^2=2(1-\sqrt{v}\bar f)\le4L^2d$. Hence $\sum_x|f_x^2-v^{-1}|\le4L\sqrt d$. Extend $Y$ by zero at the untested boundary. Then
$$
            v^{-1}\sum_{x\in B} Y_x\le32Dd+4aL\sqrt d\le 2a/3-3z .
$$
The boundary occupies at most $3/L$ of the sites (the forward faces omit the three upper vertex layers). Since $1/L=o(z)$, the average over interior sites is at most $2a/3-2z$ for large $D$. At least one of their eight coordinate parity classes has average this small. Each has at least $v/16$ sites eventually, and each consists of disjoint test cubes. The conditional probability of a low box is thus at most $8\exp[-v z^2/(2a^2)]$.

**Mass restoration.** In the comparison action force the scalar $d$ on the target box, with all other boxes carrying their usual bad-box scalars. On a good target and throughout removal of that scalar, the real part of the Dirac matrix obeys $H\ge h I$ and $H\ge W_s-dI$, where $h=m+d$. Take $m\ge -d+z/(32D)$ so $h/d\ge c_a z$. The convex combination used in the [signed restoration](sharp_spatial_negative_window.md) gives $H\ge c_a z(W_s+dI)$; its inverse has diagonal trace at most $C_a/z$. The log Pfaffian cost of forcing is at most $C_a d v/z$. This is $o(vz^2)$ because $d/z^3\to0$. Thus the actual comparison probability of a bad box is at most $\exp(-c_a v z^2)$, uniformly in the exterior, the seam, and time length. Its expected bad volume per slice is at most $N^3\exp(-c_a L^3z^2)$. The electric transfer order and the temporal winding estimate in the [original parity argument](rare_spatial_boxes_negative_gap.md) now yield
$$
 \log(\Lambda_+/\Lambda_-)
       \ge\log(1+h)-C d N^3\exp(-c_a L^3z^2).
$$
The exponent $c_a L^3 z^2$ is at least $c'_a B^5 D$ eventually, while $\log N=K\beta/4$ and $D/\beta\to1350e$. Choose $B$ large enough that $N^3\exp(-c'_a B^5D)\le N^{-2}$. Since $h\ge z/(32D)$, this proves (2) with $C_K=5B/32$. With a fixed strict mass margin choose instead a sufficiently small fixed $z$ and $h\ge c d$, so the exponent grows as $D^{3/2}$ and the gap has order $1/\beta$ as a lower bound. The argument excludes light odd states on these mass intervals. It leaves the location of the interacting Ward mass open.
