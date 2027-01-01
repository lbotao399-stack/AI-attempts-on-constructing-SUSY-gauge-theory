# Use the column field for the entire auxiliary reference

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· adjoint overlap, C16 with C14.2, C17 and C18 applications.
Li Botao, human operator. OpenAI Codex GPT-6 /root, 31 December 2026 UTC.
The [source register](sources.py) specifies the proof versions. Section numbers refer
to those versions. This is a proposed replacement for the common-pair step in
[Integrand §1](../overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md). The two errata on main still apply to the older argument.

## 1. Three different operations

At one block step let $V,U$ be the fine and coarse links. Use the original
augmented law, with independent fine and coarse repair data and the auxiliary
tree record of [Repair §§1–2](../overlap_adjoint_20261205/overlap_occupied_repair_dec24.md). Keep the original axial slice separate.
The input ket uses the independent repair $V_*$, the output ket uses $U_*$.
The *unmeasured* column $S$ in Integrand uses a third field, obtained by
clipping **raw** $V$ in its own rooted tree gauge against the replica of $U_*$.
Call this third field $X$.

**Prescription.** Use $X$ in every slot of the *compatible fine reference*,
including its stationary scalar and graph. In particular, throughout the step take

$$
\begin{array}{c|l}
\text{argument} & \text{use}\\ \hline
V & \text{physical action, kernel, raw tests, observed paths and noise}\\
V_* & P_1=P_M(V_*),\ I_1,\ C_1,\ E_{P_1}(\text{incoming coefficients})\\
X & P_0=P_M(X),\ I_0,\ C_0,\ B_0=1+C_0,\ S_z=e^{z/2}S(X)\\
U_* & H=P_{LM}(U_*),\ I_s,\ C_s,\ \text{outgoing evaluation}.
\end{array}
$$

Here $C_i=(1-P_i)G_{s+1}(\cdot)P_i$ and $I_i=I_{s+1}(\cdot)$
in the two fine rows. The subscript $0$ on this local reference has
no relation to a terminal scale. As usual an original microscopic word
acts on the left of the bare representation, including its contacts.
The raw coarse action and the actual gauges used by measured words
retain their prescribed arguments. No received word is evaluated anew at $X$.

The obstruction in [#2425](../actual_raw_repaired_common_frame_audit_20261231/README.md)
is genuine. For a root-fixed interior gauge variation, an independently
repaired boundary fit can stay fixed while the raw tree frame varies.
Separate plaquette and root-path bounds place no restriction on the relative
rotation at such a site. A contraction involving a raw path and a repaired
path need not have a small color error even when each curvature vanishes.
This invalidates that inference. It does not establish a singularity of
the physical overlap density. The [relative-frame solution](../actual_common_frame_intrinsic_C16_20261231/README.md)
uses the repaired clip in the raw frame. The prescription here uses the
same **link array** for both arguments of Curvature. It needs neither a
column perturbation estimate nor an additional gauge operator.

## 2. A common pair on the complete integration domain

For a directed fine edge $e=xy$ let $r(x)$ be the cell root and
$g_x=V_{[r(x),x]}$ its tree transport, with $g_r=1$. Let $u_e$ be identity
inside a cell and the appropriately oriented $U_*$ link across a cell face.
With $v_e=g_x V_e g_y^{-1}$ put

$$
D_e=\exp\!\left(\chi(\|v_eu_e^{-1}-1\|^2/d_0^2)
                         \log(v_eu_e^{-1})\right),\qquad
 X_e=g_x^{-1}D_e u_e g_y .                                             \tag{1}
$$

Use the constant identity outside the log chart as in Repair (1).
The $SU(2)$ chord at angle $\theta\in[0,\pi]$ is $2\sin(\theta/2)$.
Thus $\|D_e-1\|\le 2d_0$, and $X_e=V_e$ where the chord in the cutoff is
at most $d_0$. Inverting the edge conjugates the inverse defect by $u_e^{-1}$,
so (1) respects the reverse-edge rule, including where the cutoff vanishes.

For any lifted edge list $\gamma$ of length $l$, telescope the products of
$D_eu_e$ and $u_e$ in the *same* frame. Unitary multiplication is an
isometry. Consequently

$$
 \|g_x X_\gamma g_y^{-1}-u_\gamma\|\le 2d_0 l,\qquad
 \|\operatorname{Ad}(g_x X_\gamma g_y^{-1})-
              \operatorname{Ad}(u_\gamma)\|\le4d_0l .                 \tag{2}
$$

The second assertion follows by subtracting the two conjugations on
a unit Lie-algebra vector. Multiplication by the same spin character is
isometric. The replica of an elementary plaquette is identity or a coarse
plaquette up to base point and orientation. The replica of a straight
length-$L$ root segment is the specified coarse link, with the two $g$'s
identity. Thus **on every raw array**

$$
 \|1-X_p\|\le\eta+8d_0,\quad
 \|X_{[Ly,Ly+Le_\mu]}-(U_*)_{y,\mu}\|\le 2Ld_0,\quad
 \|1-(U_*)_{p'}\|<\eta.                                                \tag{3}
$$

This proof includes winding segments with the same signed relabeling
on the two spin spaces. During changes of variables a fine gauge $k$
sends $g_x$ to $k_{r(x)}g_x k_x^{-1}$ and transforms the coarse link by
the two root gauges. Hence $D_e$ transforms by conjugation at $r(x)$
and $X_e$ by the two fine gauges. For the repaired arrays transform the
Haar frames jointly by right multiplication by $k^{-1}$. The conditional
product law is preserved. The priority, axis, conjugation and instruction
laws are those of [Spin Repair](../overlap_adjoint_20261205/overlap_spin_repair_dec25.md). Transforming the
tree record and edge list together proves their symmetries term by term
or after the prescribed average. No covariance of a hard fit *with
unchanged Haar frame* is needed.

Fix the old admissible cap and clipping parameters, including the smaller
stationary graph cap, the single-lattice index cap and the holomorphic
wave margin. Inequalities (3) are precisely the two inequalities used in
choosing $d_0$ in Repair §2. For the higher-order version use its own
choices in [Order Kernels §§1, 3–4](../overlap_adjoint_20261205/overlap_order_kernels_dec26.md).
The stationary graph estimate applies to $X$ because its long terms cost
$C_L e^{-c_L d}$ and its remaining finite shapes have a curvature on the
resolved lift. The minimum period is chosen for those shapes. This is
where the smaller graph cap is used. There is no extra smallness condition
on $d_0$ due to a mismatch between columns.

## 3. Both inverse bounds precede the comparison

In [Rectangular (3)–(7)](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md) use $P_0,H,B_0,S_z$ from the table.
In particular put $\mathcal P=P_0\oplus(1-H)$ and
$R=(A_F B_0,A_G)$ with the two blocks of that same substitution. At real
parameters the fixed-space tests are

$$
 Z=R\mathcal P R^\dagger,\qquad
 Z'=\mathcal P R^\dagger R\mathcal P+1-\mathcal P .
$$

In a lifted product in either test, all fine color paths, including
paths in $P_0$ and the column, use $X$. Replace the coarse hops by the
straight paths using (3), then exchange adjacent steps on this one field.
This is exactly the length-polynomial sorting error of
[Curvature §§2–3](../overlap_adjoint_20261205/overlap_occupied_curvature_dec24.md). In particular its (5) gives
$C\delta L^{54}$ for the Gram discrepancy and $CL^{14}$ for the
covariantized free resolvent. The multiplication defect included there
gives $C\delta L^{68}\le1/2$ for each test under (1) of that note.
The Neumann sums in (6) and the common real spectral interval follow.
$Z$ gives surjectivity and $Z'$ gives injectivity on the active range.
This order avoids assuming equality of the two occupied indices.
The inverse costs $CL$ in operator norm and the quaternionic determinant is
positive. At complex wave use the analytic perturbation of the real
inverse in Rectangular §2, continuing the removal row as a row. For
$|z|\le y^{-1/2}$ the required disk is reached at fixed $L$ by delay.
The complex calculation does not conjugate $z$.

In particular the $C\delta L^{180}$ zero-wave graph estimate, both
$CL^{100}$ internal sums, the $CL^{-3/2}$ fine and $CL^{5/2}$ coarse end
sums, the extensive local logarithm, and the differentiated estimates
of Curvature §4 are available at their stated rates. For prescribed
additional orders use Order Kernels with its increased powers.
None of these inversions uses $P_1$. The displacement of the reference
is small, even when $V_*$ and $X$ are far apart.

## 4. Transfer of an arbitrary ket

Write $v_i=e^{-I_i}\exp(d\Gamma(C_i))\Psi_{P_i}$. Designate the
comparison regions as in [assembly](assembly.md). Starting at $X$,
change the assigned links to $V_*$, joining groups when a plaquette
can read changes from both. On an intact configuration unassigned
links agree. At each intermediate field a plaquette has the value of
one endpoint field. The two endpoint caps therefore suffice for
every intermediate **single-lattice** projection, including the common
rank congruence modulo four of [Bands (6)](../overlap_adjoint_20261205/overlap_occupied_bands_dec24.md).
There is no assertion of a compression gap at a hybrid.

For successive projections $P^-,P^+$ use the centered rotation
$\exp D(P^+)\exp[-D(P^-)]$ of [Rotation (1)](../overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md),
project its operator charge modulo four as in (2) there, and dress on
the two sides including $\exp(I^- - I^+)$. Each signed operator $Q_j$
takes the preceding dressed ket to the next. There is no division by a
pairing of these kets. Consequently, for **every** incoming polynomial $F$,

$$
 \mathcal C_{S_z} E_{P_1}(F)v_1
 =\mathcal C_{S_z} E_{P_1}(F)Q_k\cdots Q_1v_0.                        \tag{4}
$$

This is pointwise at fixed real links and tags and holds on the complex
wave disk. The left side is the original transfer with its original
column. The right side has an invertible compatible reference.
Strip its scalar and graph only once. With the notation of Integrand (1)
the coefficient multiplying the coarse reference is now

$$
 \exp[I_s(U_*)-I_{s+1}(X)+\log\lambda_z]\,
 \exp\!\left(\sum_{ij}(Y_z-C_s)_{ij}p_i h_j\right)\mathcal W_z(F).       \tag{5}
$$

$\mathcal W_z$ has the ordered signs in [Regions §2](../overlap_adjoint_20261205/overlap_occupied_regions_dec24.md).
Use $B_0 K A_F$ for the internal oblique projection. Put $1-P_1$
on incoming particle arguments and $P_1$ on incoming holes. The comparison
list uses raw canonical arguments. Replacing $P_1$ by $P_0$ in an incoming
argument does not follow from (4). The distinction survives when a word
vanishes on the physical vacuum and when its saturated coefficient is
nonzero. The initial bare change of [Startup (1)](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md) is unchanged.

Apply (4) successively at fixed external sources before taking their
coefficients. All physical finite integrals, including the complete
marked ket at a prescribed common sequence of physical parameters and
wave trials, therefore have the same value. Equations (4)–(5) define
a new calculation of the signed arrays. They do not identify a short
rooted part of one expansion with a short rooted part of another.
