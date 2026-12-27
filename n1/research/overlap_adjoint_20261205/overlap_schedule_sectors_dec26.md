# The vacuum sectors of all local fields: one commutant, clustering in space, and constant chiral correlations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D12, D08, D09, F01, F05 and F10.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3** and [Schedule operators](overlap_schedule_operators_dec26.md), blob **5fdc4007b02847b5bae766d53876d553a19fee4e**, here called *Operators*, which is not in this main yet. Use

* [Schedule symmetry](overlap_schedule_symmetry_dec26.md), blob **3d37f7dc1b91786a7556e9a66f32785911267f97**, here called *Symmetry*,
* [Generation](overlap_schedule_generation_dec26.md), blob **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**,
* [Forward cone §5](overlap_forward_cone_dec26.md), blob **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**,
* [Rotations §6](overlap_rotations_dec26.md), blob **85f13a2f3805d247d5966581607b14f31523f1a6**,
* [Charge limits §§2–3](overlap_charge_limits_dec26.md), blob **1674ccac109997ba31e4f3eac881633488875086**,
* [Norm charges §§1–2](overlap_norm_charges_dec26.md), blob **1e98715c10fbfb5ad50f63ccba0405e9e37b9994**,
* [Algebra §3](overlap_supercharge_algebra_dec25.md), blob **5d6e73239bb2937d3225e85794f27910c7446791**,
* [Older fields, Theorem 2](overlap_schedule_older_fields_dec26.md), blob **9619a59c52f07cfea9d24405b46bfa1a675e0575**,
* [Clustered sectors](overlap_clustered_sectors_dec25.md), blob **ae5e9fe1fcda522f1bd1a6995dfafc151b35fb0b**, and
* for Theorem 5 [Short §2](overlap_schedule_short_distance_dec26.md), blob **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**, and [Field equations, Theorem 1](overlap_schedule_field_equations_dec26.md), blob **674823e519b703f01a1f50f78ac91f3258a65b38**.

Operators gives a Wightman theory for the local fields of every dimension on the common schedule, with the
supercharges, but without uniqueness of the vacuum. The functional may be a mixture. For the older functional and
words in 30 fields Clustered sectors splits it with the theorem of Choquet into parts that cluster on average. That
needs no hypothesis on the vacuum energy. Here the analogue for all fields on the common schedule is shown at real
time, for the vacuum energy zero, by another argument. It uses the energy bounds of Operators, which come from the
chessboard inequality, and not this inequality itself.

* Each vector that is invariant under translations is invariant under the Poincaré group and is killed by all charges
  (Theorem 1). The proof is short: turn a word by the full angle $2\pi$.
* The bounded operators that commute with all fields form an abelian algebra. It is given by the averages of local
  operators, and it commutes with the Poincaré group and the charges (Theorem 2). So the decomposition into sectors is
  unique (Theorem 3).
* In almost every sector Theorems 1–4 of Operators hold, with the same constants in the energy bounds, the vacuum is
  unique, the fields are irreducible, and the charges annihilate the vacuum. Correlations cluster when a local
  operator is moved to infinity in space, in each direction and not only on average (Theorem 3). So no vector in the
  domain $\bigcap_kD(H^k)$ of a sector has different limits in different directions, as a domain wall would have.
* The value of a field in a sector is zero if the field is a variation under a charge or not a scalar. The
  correlations of chiral fields at different points are constant, and in each sector they are products of values
  (Theorem 4). For the gluino bilinear $\varphi$ all functions $\langle\varphi(x_1)\cdots\varphi(x_n)\rangle$ are
  moments of one probability measure on $\mathbb C$.
* Almost every sector has all local fields: a field that is not null is nonzero in almost every sector (Theorem 5).

It is not decided whether there is more than one sector. The result is conditional on the packets cited and on their
November inputs, and on $e=0$. Spin is antiperiodic on all four axes. No grade is changed here.

## 1. Statements

We use the notation of Operators §1: $\omega$, $\mathcal H$, $\Omega$, $\mathcal Q_{\bar w}$, the operators
$\varphi_V(h)$ on $\mathcal D_\infty=\bigcap_kD(H^k)$, the algebras $\mathcal P(B)$ and $\mathcal P_{\rm loc}$, the
representation $U$ of the universal cover of the Poincaré group, and the closed charges $Q_\alpha$,
$\overline Q_{\dot\alpha}$. **We assume $e=0$ everywhere.** $A^*$ is the adjoint of $A\in\mathcal P_{\rm loc}$ on
$\mathcal D_\infty$. It is in $\mathcal P_{\rm loc}$ by Operators, Theorem 2. $\mathcal H$ is separable, since words
with profiles in a countable dense set are total. For $x=(t,\mathbf x)$ let
$U(x)=e^{\mathrm i(tH-\mathbf x\cdot\mathbf P)}$ and $A_x=U(x)AU(x)^{-1}$. $\mathsf E$ is the projection to the
vectors that are invariant under all translations. If $\psi\in\mathsf E\mathcal H$, then $H\psi=0$. So
$\mathsf E\mathcal H\subset\mathcal D_\infty$, and for $A\in\mathcal P_{\rm loc}$ by (5) of Operators
$$
                 \|A\psi\|\le C_A\|\psi\|\qquad(\psi\in\mathsf E\mathcal H) .                                                                              \tag{1}
$$
So $\mathsf EA\mathsf E$ is a bounded operator, for each local operator $A$. This is what makes the following simple.

For $f\in C_c^\infty$ with support in $0<x_4<\varepsilon$ and $f_t=f(\cdot,t)$ on the slice $x_4=t$ we also use the
operators of Operators §3,
$$
       \mathbf O(V;f)=\int_0^\varepsilon e^{-tH}\varphi_V(f_t)\,e^{-(\varepsilon-t)H}dt,\qquad \mathbf O(V;f)[F]=[\overline O(V;f)\,T_{\varepsilon e_4}F] .                     \tag{1a}
$$
They are bounded by (1) of Operators, since $t$ and $\varepsilon-t$ are bounded from below on the support, and the
second formula is (2) there for $f=\chi\otimes g$. It holds for all $f$, since both sides are linear and continuous in
$f$. $\mathbf O(V;f)^*$ is an operator of the same kind with $\theta V$ and the reflected function.

**Theorem 1 (invariant vectors).** *Let $\psi\in\mathsf E\mathcal H$. Then $U(g)\psi=\psi$ for all $g$, and
$Q_\alpha\psi=Q_\alpha^*\psi=0$. If $F$ is an odd word, then $\mathsf E[F]=0$.*

The statement on the charges is Forward cone, Theorem 3 (e). The others are new here.

**Theorem 2 (the commutant).** *Let $\mathcal C$ be the algebra generated by the operators $\mathsf EA\mathsf E$ on
$\mathsf E\mathcal H$ with $A\in\mathcal P_{\rm loc}$.*

* *(a) $\mathcal C$ is commutative, and $\mathsf EA\mathsf E=0$ for odd $A$. Its weak closure $\mathcal M$ is a
  maximal abelian algebra of operators on $\mathsf E\mathcal H$, with the cyclic vector $\Omega$.*
* *(b) For each $z\in\mathcal M$ there is a unique bounded operator $\widehat z$ on $\mathcal H$ with*
$$
                 \boxed{\ \widehat z\,A\,\Omega=A\,z\,\Omega\quad(A\in\mathcal P_{\rm loc})\ },\qquad\|\widehat z\|=\|z\| .                                                        \tag{2}
$$
  *$z\mapsto\widehat z$ is an isomorphism of $\mathcal M$ to a von Neumann algebra $\mathcal Z$ on $\mathcal H$, with
  $(\widehat z)^*=\widehat{z^*}$. $\widehat z$ commutes with all $U(g)$, and
  $\widehat zQ_\alpha\subset Q_\alpha\widehat z$, $\widehat zQ_\alpha^*\subset Q_\alpha^*\widehat z$. $\widehat z$
  maps $\mathcal D_\infty$ to itself and commutes there with each $\varphi_V(h)$.*
* *(c) $\mathcal Z$ is the set of all bounded operators $T$ with
  $\langle\psi',T A\psi\rangle=\langle A^*\psi',T\psi\rangle$ for all $A\in\mathcal P_{\rm loc}$ and
  $\psi,\psi'\in\mathcal P_{\rm loc}\Omega$. So the commutant of all local fields is abelian.*
* *(d) For $A,B,B'\in\mathcal P_{\rm loc}$ and $z_A=\mathsf EA\mathsf E$*
$$
        \lim_{|\mathbf x|\to\infty}\big\langle B'\Omega,\,A_{(0,\mathbf x)}\,B\,\Omega\big\rangle=\big\langle B'\Omega,\,\widehat z_A\,B\,\Omega\big\rangle .                         \tag{3}
$$

**Theorem 3 (sectors).** *There are a standard probability space $(\Lambda,\mu)$ and a decomposition*
$$
        \mathcal H=\int^\oplus\mathcal H_\lambda\,d\mu(\lambda),\qquad\Omega=\int^\oplus\Omega_\lambda\,d\mu(\lambda),\quad\|\Omega_\lambda\|=1,\qquad
        U=\int^\oplus U_\lambda ,\quad Q_\alpha=\int^\oplus Q_{\alpha,\lambda} ,                                                                              \tag{4}
$$
*in which $\mathcal Z$ is the algebra of diagonal operators, and $\varphi_V(h)=\int^\oplus\varphi_{V,\lambda}(h)$ on
$\mathcal D_\infty$ for all $V$ and $h$. For almost every $\lambda$ the following holds.*

* *(a) $U_\lambda$ is a continuous unitary representation of the universal cover of the Poincaré group with
  $H_\lambda\ge|\mathbf P_\lambda|$. The operators $\varphi_{V,\lambda}(h)$, for $V$ of all dimensions and
  $h\in\mathcal S(\mathbb R^4)$, satisfy Theorems 2 and 3 of Operators on
  $\mathcal D_{\infty,\lambda}=\bigcap_kD(H_\lambda^k)$: (5) with the same constants, the adjoint, covariance, graded
  locality, and a dense domain $\mathcal P_{{\rm loc},\lambda}\Omega_\lambda$.*
* *(b) $Q_{\alpha,\lambda}\Omega_\lambda=Q_{\alpha,\lambda}^*\Omega_\lambda=0$. The charges satisfy the algebra (30)
  of Forward cone with $H_\lambda$ and $\mathbf P_\lambda$, and (8), (9) and (10) of Operators.*
* *(c) The vectors invariant under translations are the multiples of $\Omega_\lambda$. Each bounded operator that
  commutes with all $\varphi_{V,\lambda}(h)$ is a number.*
* *(d) For all $\psi,\psi'\in\mathcal H_\lambda$*
$$
      \boxed{\ \lim_{|\mathbf x|\to\infty}\big\langle\psi',e^{-\mathrm i\mathbf x\cdot\mathbf P_\lambda}\psi\big\rangle=\langle\psi',\Omega_\lambda\rangle\langle\Omega_\lambda,\psi\rangle\ },\qquad
      \lim_{|\mathbf x|\to\infty}\big\langle\psi',A_{(0,\mathbf x)}\psi\big\rangle=\langle\Omega_\lambda,A\,\Omega_\lambda\rangle\,\langle\psi',\psi\rangle ,                             \tag{5}
$$
  *the second for $A\in\mathcal P_{{\rm loc},\lambda}$ and $\psi,\psi'\in\mathcal D_{\infty,\lambda}$.*

*If $\omega'$ is a positive functional on $\mathcal P_{\rm loc}$ with $\omega'(A^*A)\le c\,\|A\Omega\|^2$, then
$\omega'(A)=\int f(\lambda)\langle\Omega_\lambda,A_\lambda\Omega_\lambda\rangle d\mu(\lambda)$ with $0\le f\le c$.*

*The decomposition is unique: let $\mathcal H=\int^\oplus\mathcal H'_\kappa d\nu(\kappa)$ be a decomposition for which
the closures of all $\varphi_V(h)$ are decomposable, such that for almost every $\kappa$ only numbers commute with the
fields. Then its diagonal operators are $\mathcal Z$.*

So the sectors are determined by the vacuum functional, and every part of it is a mixture of them.

**Values.** By covariance $\mathsf E\varphi_V(h)\mathsf E=z_V\int h$ with $z_V\in\mathcal M$. As a function on
$\Lambda$ it is the value of the field in the sector:
$\langle\Omega_\lambda,\varphi_{V,\lambda}(h)\Omega_\lambda\rangle=z_V(\lambda)\int h$. The fields are centered, so
$\int z_Vd\mu=0$. Call $V\in\mathcal Q_{\bar w}$ *chiral* if $\bar{\mathsf Q}_{\dot\alpha}V=0$ for both $\dot\alpha$.
The scalar $\varphi$ of Algebra (13) is chiral. That is a statement for the older functional, and it holds here by the
last sentence of Symmetry, Theorem 1. $\varphi$ and $\bar\varphi$ are the gluino bilinears of the two chiralities in
the free limit. Let $S_{V_1\cdots V_n}(x_1,\dots,x_n)$ be the function of Operators, Lemma 2, for the correlations at
different Euclidean points, and $S^\lambda_{V_1\cdots V_n}$ that of the sector $\lambda$.

**Theorem 4 (values and chiral fields).**

* *(a) $|z_V(\lambda)|\le C_{\bar w}|V|$. $z_{D(g)V}=z_V$ for $g\in SL(2,\mathbb C)$, and
  $z_{\mathsf Q_\alpha V}=z_{\bar{\mathsf Q}_{\dot\alpha}V}=0$. So $z_V=0$ if $V$ has no scalar part, and for
  derivatives of fields.*
* *(b) If $V_1,\dots,V_n$ are chiral, then for all different points*
$$
     \boxed{\ S_{V_1\cdots V_n}(x_1,\dots,x_n)=\int\prod_iz_{V_i}(\lambda)\,d\mu(\lambda)\ },\qquad S^\lambda_{V_1\cdots V_n}(x_1,\dots,x_n)=\prod_iz_{V_i}(\lambda)\quad\text{for almost all }\lambda .      \tag{6}
$$
* *(c) There is an invertible map $\sigma$ of $\Lambda$, up to null sets, that preserves $\mu$, with
  $z_\varphi\circ\sigma=-z_\varphi$. If $z_\varphi\ne0$ on a set of positive measure, there are at least two
  inequivalent sectors.*

So $\langle\varphi(x_1)\cdots\varphi(x_n)\rangle=\int z_\varphi^n\,d\mu$ exactly, at all distances, and it is zero for
odd $n$. The two-point function of $\varphi$ with itself is a constant, and $\langle\varphi(x)\bar\varphi(y)\rangle$,
which is not constant, tends to a multiple of $\int|z_\varphi|^2d\mu$ at large distance, since
$z_{\theta V}=\overline{z_V}$ by the adjoint in Operators, Theorem 2, and $\theta\varphi$ is a multiple of
$\bar\varphi$: the reflection exchanges the two charged scalars, see Older fields, Theorem 2 (c).

**Theorem 5 (all fields in almost every sector).** *For almost every $\lambda$ the map $V\mapsto\varphi_{V,\lambda}$
is injective on $\mathcal Q_{\bar w}$, for all $\bar w$ and both parities. The even and the odd subspace of
$\mathcal H_\lambda$ are infinite dimensional.*

## 2. Proof of Theorem 1

$\mathsf E$ commutes with $U(g)$ for all $g$, because the translations are a normal subgroup. So it commutes with the
generator $K_k$ of the boosts in the direction $k$, see Rotations §6, and with its functions.

*Small angles.* Let $F$ be a word with supports in a ball $B$ of radius $\rho$ whose center $y$ has $y_4>\rho$. For an
angle $\theta$ let $F_\theta$ be the word turned about $y$ in the plane $(4,k)$, with the matrices $D$. Its supports
are in $B$, so $F_\theta$ is in $x_4>0$ for each $\theta$. It differs from the word $R^{(4k)}_\theta F$, turned about
the origin, by a translation, and $\mathsf E[T_vF']=\mathsf E[F']$ if both words are in $x_4>0$: for $v$ in space by
definition, and for $v=te_4$ since $\mathsf Ee^{-tH}=\mathsf E$. By Symmetry, Theorem 4 (b),
$e^{-\theta K_k}[F]=[R^{(4k)}_\theta F]$ for small $\theta$. Apply $\mathsf E$. So
$$
                 e^{-\theta K_k}\,\mathsf E[F]=\mathsf E[F_\theta]                                                                                                                                      \tag{7}
$$
for $|\theta|<\theta_F$, and in particular $\mathsf E[F]\in D(e^{-\theta K_k})$ for these $\theta$.

*All angles.* Let $c=\mathsf E[F]$, and let $T$ be the set of all $\theta\ge0$ such that (7) holds on $[0,\theta]$. If
$\theta\in T$, apply the first step to the word $F_\theta$. It gives
$e^{-\theta'K_k}e^{-\theta K_k}c=\mathsf E[F_{\theta+\theta'}]$ for small $\theta'\ge0$, so $T$ is open to the right.
Let $\theta_n\in T$ increase to $\theta$. The vectors $\mathsf E[F_{\theta_n}]$ converge in the norm, since
$\theta\mapsto[F_\theta]$ is continuous. This follows from Operators, Lemma 2 (c): $[F_\theta]$ is the integral of the
profiles of $F$ against the vectors of the turned fields at the turned points, and these vectors are continuous in the
norm, uniformly on the compact supports. In the spectral measure $\nu_c$ of $K_k$ the integrals
$\int e^{-2\theta_ns}d\nu_c$ are bounded, so $c\in D(e^{-\theta K_k})$ by the lemma of Fatou, and
$e^{-\theta_nK_k}c\to e^{-\theta K_k}c$. So $\theta\in T$, and $T=[0,\infty)$.

*The full turn.* For $\theta=2\pi$ the points return, and $D(-1)=(-1)^b$ on fields of parity $b$ by Symmetry, Theorem
2 (b). So $F_{2\pi}=(-1)^{|F|}F$, and
$$
                 \boxed{\ e^{-2\pi K_k}\,\mathsf E[F]=(-1)^{|F|}\,\mathsf E[F]\ } .                                                                                                                     \tag{8}
$$
$e^{-2\pi K_k}$ is a positive operator without kernel. So $\mathsf E[F]=0$ for odd $F$. For even $F$ the measure
$\nu_c$ is concentrated where $e^{-2\pi s}=1$, that is at $s=0$. So $K_k\mathsf E[F]=0$.

Each word in $x_4>0$ satisfies the hypothesis on $B$ after a translation in the direction $4$, which does not change
$\mathsf E[F]$. The vectors $\mathsf E[F]$, together with $\Omega$, span a dense subspace of $\mathsf E\mathcal H$.
$K_k$ is closed, and $K_k\Omega=0$. So $K_k=0$ on $\mathsf E\mathcal H$. The boosts generate $SL(2,\mathbb C)$, so
$U(g)\psi=\psi$ for all $g$. By (28) of Forward cone, which holds on $\mathcal H$ by Generation, Corollary 2,
$$
      \|Q_\alpha\psi\|^2+\|Q_\alpha^*\psi\|^2=a\,\langle\psi,(H+\mathbf n_\alpha\cdot\mathbf P)\psi\rangle=0 .\qquad\square
$$

Uniqueness of the vacuum is not used here, and (7) of Operators, the locality at real time, is not used. Its Euclidean
form is used: $\omega$ is defined on words at all different points, with the graded symmetry, and it is invariant
there under $\mathrm{Spin}(4)$. The word is turned through configurations in which the times do not have the order of
the factors. For covariant fields without locality the statement can fail.

## 3. Proof of Theorem 2

**Averages.** Let $Q_R$ be the box $0\le t\le R$, $3R\le x_1\le4R$, $0\le x_2,x_3\le R$ in real space-time. If $B$ is
a bounded set, then $B$ and $B+x$ are spacelike to each other for all $x\in Q_R$ and large $R$, since $x_1-|t|\ge2R$.
The mean of $U(x)^{\pm1}$ over $x\in Q_R$ is a function of $H$ and $\mathbf P$ that is bounded by one, equal to one at
zero, and tends to zero at each other point for $R\to\infty$, since its absolute value is a product of four functions
$|\frac{\sin u}u|$. So it tends to $\mathsf E$ strongly.

(a) Let $A,B\in\mathcal P_{\rm loc}$ have the parities $|A|,|B|$, and let $\psi,\psi'\in\mathsf E\mathcal H$. By (1)
all vectors are defined, and by locality, (7) of Operators,
$$
   \langle A^*\psi',B_x\psi\rangle=(-1)^{|A||B|}\langle B_x^*\psi',A\psi\rangle\qquad(x\in Q_R,\ R\ \text{large}).
$$
Here $B_x\psi=U(x)B\psi$ and $B_x^*\psi'=U(x)B^*\psi'$. Take the mean over $Q_R$ and let $R\to\infty$. This gives
$$
   \langle\psi',\mathsf EA\mathsf EB\mathsf E\psi\rangle=(-1)^{|A||B|}\langle\psi',\mathsf EB\mathsf EA\mathsf E\psi\rangle .                                                                       \tag{9}
$$
For odd $A$ and $B=A^*$ let $c=\mathsf EA\mathsf E$. Then $cc^*+c^*c=0$, so $c=0$. So $\mathcal C$ is commutative. It
contains $1$ and the adjoints. $\{\mathsf EA\mathsf E\Omega\}=\mathsf E\mathcal P_{\rm loc}\Omega$ is dense in
$\mathsf E\mathcal H$. A commutative von Neumann algebra with a cyclic vector is maximal abelian:
$\mathcal M=\mathcal C''=\mathcal C'$.

(b) Let $z\in\mathcal M$ and $A\in\mathcal P_{\rm loc}$. $z\Omega\in\mathsf E\mathcal H\subset\mathcal D_\infty$, so
$Az\Omega$ is defined. The operator $b=\mathsf EA^*A\mathsf E$ is in $\mathcal C$ and positive, and commutes with $z$.
So
$$
   \|Az\Omega\|^2=\langle z\Omega,b\,z\Omega\rangle=\langle b^{1/2}\Omega,z^*z\,b^{1/2}\Omega\rangle\le\|z\|^2\langle\Omega,b\,\Omega\rangle=\|z\|^2\|A\Omega\|^2 .                             \tag{10}
$$
So (2) defines a bounded operator with $\|\widehat z\|\le\|z\|$. For $x\in\mathbb R^4$ one has
$\widehat zU(x)A\Omega=A_xz\Omega=U(x)Az\Omega$. So $\widehat z$ commutes with the translations and with $\mathsf E$.
It maps $\mathcal D_\infty$ to itself. $\widehat z\,\mathsf EA\Omega=\mathsf EAz\Omega=z\,\mathsf EA\Omega$, so
$\widehat z=z$ on $\mathsf E\mathcal H$. Hence $\|\widehat z\|=\|z\|$.

*Products and adjoints.* For $A,B\in\mathcal P_{\rm loc}$ one has $\widehat zAB\Omega=ABz\Omega=A\widehat zB\Omega$.
$\mathcal P_{\rm loc}\Omega$ is dense in $\mathcal D_\infty$ in all norms $\|(1+H)^k\cdot\|$, by Operators, Theorem 3
(c). So $\widehat zA=A\widehat z$ on $\mathcal D_\infty$ by (5) of Operators. $C_c^\infty$ is dense in
$\mathcal S(\mathbb R^4)$, so this holds for all $\varphi_V(h)$. With $h=\eta\otimes g$ and $\eta\to\delta_0$ it holds
for the forms $\varphi_V(g)$ at a sharp time, by (3) of Operators, and so $\widehat z$ commutes with the operators
(1a). Then $\widehat z\,\widehat{z'}A\Omega=\widehat zAz'\Omega=A\widehat zz'\Omega=Azz'\Omega$. And
$$
   \langle B\Omega,\widehat zA\Omega\rangle=\langle\Omega,(\mathsf EB^*A\mathsf E)\,z\,\Omega\rangle=\langle z^*\Omega,B^*A\Omega\rangle=\langle Bz^*\Omega,A\Omega\rangle ,
$$
so $(\widehat z)^*=\widehat{z^*}$. $\mathcal Z$ is weakly closed by (c), which is proved without this.

*Symmetries.* By Theorem 1 and (6) of Operators $U(g)\widehat zA\Omega=U(g)AU(g)^{-1}z\Omega=\widehat z\,U(g)A\Omega$.
By (8) of Operators and Theorem 1, with $[Q_\alpha,A\}\in\mathcal P_{\rm loc}$,
$$
  Q_\alpha\widehat zA\Omega=Q_\alpha Az\Omega=[Q_\alpha,A\}z\Omega\pm AQ_\alpha z\Omega=[Q_\alpha,A\}z\Omega=\widehat z\,[Q_\alpha,A\}\Omega=\widehat z\,Q_\alpha A\Omega .
$$
$\mathcal P_{\rm loc}\Omega$ is a core for $Q_\alpha$: $\|Q_\alpha\psi\|\le C\|(1+H)^{1/2}\psi\|$, it is a core for
$H$, and $D(H)$ contains the core $\mathcal D_0$ of Forward cone, Theorem 3 (a). So
$\widehat zQ_\alpha\subset Q_\alpha\widehat z$. The same holds for $\overline Q_{\dot\alpha}$, and so for
$Q_\alpha^*$.

(c) By (b) $\mathcal Z$ is in the set. Let $T$ be in the set. We show first that $T\Omega$ is invariant under
translations. For $A\in\mathcal P_{\rm loc}$ and $x\in\mathbb R^4$
$$
       \langle T^*\Omega,U(x)A\Omega\rangle=\langle\Omega,TA_x\Omega\rangle=\langle A_x^*\Omega,T\Omega\rangle=\langle A^*\Omega,U(x)^{-1}T\Omega\rangle .
$$
As a function of $x$ the left side is the transform of a finite measure with support in the closed forward cone, and
the right side that of one with support in the negative of this cone. So the measure is concentrated at zero, and the
function is constant. $\mathcal P_{\rm loc}\Omega$ is dense. So $T^*\Omega$ and $T\Omega$ are invariant under
translations, and $\eta=T\Omega\in\mathsf E\mathcal H$. For $A,B\in\mathcal P_{\rm loc}$ now
$\langle B\Omega,TA\Omega\rangle=\langle A^*B\Omega,T\Omega\rangle=\langle B\Omega,A\eta\rangle$, so $TA\Omega=A\eta$.
Hence $TU(x)A\Omega=A_x\eta=U(x)TA\Omega$, and $T$ commutes with the translations and with $\mathsf E$. It maps
$\mathcal D_\infty$ to itself, and $TAB\Omega=AB\eta=ATB\Omega$ shows as above that $TA=AT$ on $\mathcal D_\infty$.
Let $t$ be the restriction of $T$ to $\mathsf E\mathcal H$. Then
$t\,\mathsf EA\mathsf E=\mathsf ETA\mathsf E=\mathsf EA\mathsf E\,t$ there. So $t\in\mathcal C'=\mathcal M$ and
$TA\Omega=At\Omega$, that is $T=\widehat t$. The set is closed under adjoints and weakly closed, and by (b)
$\mathcal Z$ is an algebra. So it is a von Neumann algebra.

*Fewer fields.* Let $\mathcal P_{30}\subset\mathcal P_{\rm loc}$ be generated by the smeared $30$ fields of dimension
$3$ and $\frac72$. It contains the adjoints of its elements, since $\theta$ maps these fields to themselves. By
Generation, Theorem 2 (b), and the proof of Operators, Theorem 3 (c), $\mathcal P_{30}\Omega$ is dense. Then (c) holds
with $\mathcal P_{30}$ in place of $\mathcal P_{\rm loc}$, *with the same $\mathcal Z$*. Indeed the proof above gives
an operator $t$ on $\mathsf E\mathcal H$ with $TA\Omega=At\Omega$ for $A\in\mathcal P_{30}$ that commutes with all
$\mathsf EA\mathsf E$, $A\in\mathcal P_{30}$. These generate a commutative algebra with the cyclic vector $\Omega$. So
its weak closure is maximal abelian. It is contained in $\mathcal M$, so it is $\mathcal M$. Hence $t\in\mathcal M$
and $T=\widehat t$.

(d) **Lemma 1.** *For $\psi,\psi'\in\mathcal H$ one has
$\langle\psi',e^{-\mathrm i\mathbf x\cdot\mathbf P}\psi\rangle\to\langle\psi',\mathsf E\psi\rangle$ for
$|\mathbf x|\to\infty$. This holds for each continuous unitary representation of the universal cover of the Poincaré
group with $H\ge|\mathbf P|$.*

*Proof.* Let $\psi=(1-\mathsf E)\psi$, and let $\nu$ be the spectral measure of $(H,\mathbf P)$ in $\psi$. We show
that the spectral measure of $\mathbf P$ in $\psi$ is absolutely continuous. Then the lemma is that of Riemann and
Lebesgue. Let $N\subset\mathbb R^3$ be a Borel set of measure zero, $1_N(\mathbf P)$ its spectral projection, and
$w\ge0$ a continuous function of compact support on $SL(2,\mathbb C)$ with $w(1)>0$. The function
$1_N((gp)_{\rm space})$ of $(g,p)$ is a Borel function, so by the theorem of Tonelli
$$
      \int dg\,w(g)\,\|1_N(\mathbf P)U(g)\psi\|^2=\int d\nu(p)\int dg\,w(g)\,1_N\big((gp)_{\rm space}\big) .                                                                                      \tag{11}
$$
$\nu$ has no mass at $p=0$. For $p\ne0$ in the closed forward cone the orbit of $p$ is a mass shell or the cone
without its tip. It is parametrized by the momentum in space, and $g\mapsto(gp)_{\rm space}$ is a submersion. So the
inner integral is zero. Hence $1_N(\mathbf P)U(g)\psi=0$ for almost all $g$ near $1$. Let such $g$ tend to $1$. So
$1_N(\mathbf P)\psi=0$. $\square$

For (3) let $|\mathbf x|$ be large. Then $A_{(0,\mathbf x)}$ and $B$ commute up to the sign, so the left side of (3)
without the limit is $\pm\langle B^*B'\Omega,e^{-\mathrm i\mathbf x\cdot\mathbf P}A\Omega\rangle$, and it tends to
$\pm\langle B^*B'\Omega,\mathsf EA\Omega\rangle$. For odd $A$ this is zero, and $z_A=0$. For even $A$ it is
$\langle B'\Omega,Bz_A\Omega\rangle=\langle B'\Omega,\widehat z_AB\Omega\rangle$. $\square$

## 4. Proof of Theorem 3

$\mathcal Z$ is an abelian von Neumann algebra on a separable space. So there are a standard measure space
$(\Lambda,\mu)$ and a decomposition of $\mathcal H$ as in (4) with $\mathcal Z=L^\infty(\Lambda,\mu)$ as the diagonal
operators. $\Omega$ is separating for $\mathcal Z$, since $\widehat z\Omega=0$ gives $z\Omega=0$ and
$\widehat zA\Omega=Az\Omega=0$. So $\|\Omega_\lambda\|\ne0$ almost everywhere, and we may take $\|\Omega_\lambda\|=1$
by the choice of $\mu$. Then $\mu$ is a probability measure and $\langle\Omega,\widehat z\Omega\rangle=\int z\,d\mu$.
$\mathcal Z\Omega=\mathcal M\Omega$ is dense in $\mathsf E\mathcal H$. So
$$
      \mathsf E\mathcal H=\Big\{\int^\oplus f(\lambda)\,\Omega_\lambda\,d\mu(\lambda):\ f\in L^2(\Lambda,\mu)\Big\} .                                                                               \tag{12}
$$
A bounded operator that commutes with $\mathcal Z$ is decomposable, and its norm is the essential supremum of the
norms in the sectors. A densely defined closed operator $T$ with $\widehat zT\subset T\widehat z$ for all $z$ is
decomposable into densely defined closed operators, and $T^*$ into their adjoints (Nussbaum, Duke Math. J. 31 (1964)
33–44).

**The representation and the charges.** $U(g)$ commutes with $\mathcal Z$. A continuous unitary representation of a
locally compact group with a countable base that commutes with $\mathcal Z$ is a direct integral of continuous unitary
representations. $H$ and $\mathbf P$ are decomposable with the generators of $U_\lambda$ as parts, and
$H\ge|\mathbf P|$ holds in the parts. The charges are decomposable by Theorem 2 (b). (28) of Forward cone says that
$\|Q_\alpha\psi\|^2+\|Q_\alpha^*\psi\|^2$ is a quadratic form of $H$ and $\mathbf P$ on $D(H^{1/2})$. This and the
operators $\{Q_\alpha,Q_\beta\}(1+H)^{-1}$, $\{Q_\alpha,Q_\beta^*\}(1+H)^{-1}$ give the algebra (30) there in almost
every sector. $H_\lambda\Omega_\lambda=0$ gives
$Q_{\alpha,\lambda}\Omega_\lambda=Q_{\alpha,\lambda}^*\Omega_\lambda=0$.

**The fields.** For $V\in\mathcal Q_{\bar w}$, $h\in\mathcal S(\mathbb R^4)$ and $k\ge0$ the operator
$$
           T_k(V,h)=(1+H)^k\,\varphi_V(h)\,(1+H)^{-k-2m}
$$
is bounded by $C_k|V|\|h\|_{(k+m)}$ and commutes with $\mathcal Z$. Choose countable sets $\mathcal Q_0$,
$\mathcal S_0$, $G_0$ that are dense in the spaces $\mathcal Q_{\bar w}$, in $\mathcal S(\mathbb R^4)$ and in the
group. They can be chosen closed under rational combinations with coefficients in $\mathbb Q+\mathrm i\mathbb Q$,
under $\partial_\nu$, complex conjugation, $\theta$, the maps $\mathsf Q_\alpha,\bar{\mathsf Q}_{\dot\alpha}$ and the
action of $G_0$, and such that $\mathcal S_0\cap C_c^\infty(O)$ is dense in $C_c^\infty(O)$ for each finite union $O$
of balls with rational data. Then for almost every $\lambda$ the following holds for all elements of these sets at
once.

* The parts $T_{k,\lambda}(V,h)$ have the bound $C_k|V|\|h\|_{(k+m)}$ and belong to one linear operator:
  $T_{k,\lambda}(V,h)=(1+H_\lambda)^k\varphi_{V,\lambda}(h)(1+H_\lambda)^{-k-2m}$. They are linear in $V,h$ over
  $\mathbb Q+\mathrm i\mathbb Q$.
* The relations of Operators, Theorems 2, 3 and 4 (a) hold: the commutator with $H$, the adjoint, covariance under
  $G_0$, locality for functions with supports in two such sets $O_1,O_2$ that are spacelike to each other, and the
  commutators with the charges. Each of them is an identity between decomposable bounded operators after
  multiplication with a power of $(1+H)^{-1}$.

By the bounds, which are those of (5) of Operators with the same constants, $\varphi_{V,\lambda}(h)$ extends by
continuity to all $V$ and $h$, as an operator on $\mathcal D_{\infty,\lambda}$, and all relations extend. For the
locality of two functions with supports that are spacelike to each other, cut them off to compact supports. Two
compact sets that are spacelike to each other have neighborhoods $O_1,O_2$ as above. The formula
$\varphi_V(h)\psi=\int^\oplus\varphi_{V,\lambda}(h)\psi_\lambda$ extends by continuity too.

*Sharp times.* The bounded operators $e^{-\varepsilon H}\varphi_V(g)e^{-\varepsilon H}$ commute with $\mathcal Z$.
Take $V\in\mathcal Q_0$, $g$ in a countable dense set and rational $\varepsilon$, and argue in the same way with the
bound (1) of Operators. By (7) and Theorem 1 one has
$\langle z^*\Omega,[F_\theta]\rangle=\langle z^*\Omega,[F]\rangle$ for all $z\in\mathcal M$. So the values of almost
every sector on Euclidean words are invariant under $\mathrm{Spin}(4)$. So Theorem 1 and Lemma 2 of Operators hold in
almost every sector, linearly in $V$, with $\int\langle\Omega_\lambda,\cdot\,\Omega_\lambda\rangle d\mu$ equal to the
values of $\omega$, and the operators (1a) are decomposed into those of the sectors. No unsmoothed sharp-time vector is needed. For $\varepsilon>0$ use the bounded heat-sandwiched evaluation:
$
 e^{-\varepsilon H_\lambda}\varphi_{V,\lambda}(\eta\otimes g)\Omega_\lambda
 =\int\eta(t)e^{\mathrm iH_\lambda t}\bigl(e^{-\varepsilon H_\lambda}\varphi_{V,\lambda}(g)e^{-\varepsilon H_\lambda}\bigr)\Omega_\lambda\,dt.
$
This follows from the energy-sandwiched sharp-time form and the spacetime smearing in Operators, using $H_\lambda\Omega_\lambda=0$. The integrand is an actual norm-continuous vector. If $\varphi_{V,\lambda}=0$, the left side vanishes for all $\eta$, so evaluation at $t=0$ gives $\bigl(e^{-\varepsilon H_\lambda}\varphi_{V,\lambda}(g)e^{-\varepsilon H_\lambda}\bigr)\Omega_\lambda=0$ for all $\varepsilon>0,g$. Heat evolution and the slab smearing (1a) therefore give $X_{q,a}(V)_\lambda=0$ whenever the indicated spacetime field vanishes, as used in the injectivity argument.

*Cyclicity.* There is a countable set of $A_i$ in the algebra generated by the fields of $\mathcal Q_0$ and
$\mathcal S_0\cap C_c^\infty$ such that $\{A_i\Omega\}$ is dense in $\mathcal H$. So $\{A_{i,\lambda}\Omega_\lambda\}$
is total in $\mathcal H_\lambda$ for almost every $\lambda$. The core property and the spectral condition follow as in
Operators. This is (a).

**Uniqueness.** The means over $Q_R$ in §3 are functions $m_R(H,\mathbf P)$, and $m_R(H_\lambda,\mathbf P_\lambda)$
tends strongly to the projection $\mathsf E_\lambda$ to the invariant vectors of $U_\lambda$, for almost every
$\lambda$. So $\mathsf E=\int^\oplus\mathsf E_\lambda$ by dominated convergence. By (12) $\mathsf E_\lambda$ is the
projection to $\Omega_\lambda$. Now Theorem 2 (c) can be applied in the sector $\lambda$, since its proof uses only
the properties just shown. There $\mathsf E_\lambda\mathcal H_\lambda$ has dimension one, so
$\mathcal Z_\lambda=\mathbb C$. This is (c).

(d) The first formula in (5) is Lemma 1 for $U_\lambda$. For $\psi=B\Omega_\lambda$, $\psi'=B'\Omega_\lambda$ the
second one is (3) in the sector $\lambda$. For general $\psi,\psi'\in\mathcal D_{\infty,\lambda}$ use that
$\mathcal P_{{\rm loc},\lambda}\Omega_\lambda$ is dense in all norms $\|(1+H_\lambda)^k\cdot\|$ and that
$\|A_{(0,\mathbf x)}\psi\|\le C_A\|(1+H_\lambda)^{k}\psi\|$ with constants independent of $\mathbf x$.

(b) It remains to show (9) and (10) of Operators. (9) is an identity on $\mathcal D_\infty$ for each $R$, and it
extends to the sectors as above. (10) needs the estimate of $\|(1+H)^kQ_\alpha(R,\eta_R)\Omega\|$ in Proposition 1 of
Norm charges. It rests on formula (4) there for the two-point functions of the currents, which is shown in Lemma 2 and
Proposition 1 of Charge limits. The proof uses covariance and the spectral condition, the conservation of the
currents, the relations (17) of Algebra, the algebra (30) of Forward cone, and that $J$ has no part at zero momentum.
The conservation and (17) of Algebra are identities in $\mathcal Q$, so they hold in the sector.
$\mathsf E_\lambda\varphi_{J,\lambda}(h)\Omega_\lambda=0$, since $J$ is odd. So (4) of Norm charges holds in the
sector, with measures $\nu_\lambda$ and $\bar\nu_\lambda$ for $J$ and $\bar J$. (5) there bounds both of them by the
energy bounds, with constants that do not depend on $\lambda$. So Proposition 1 holds uniformly in $\lambda$. With (9)
and the energy bounds this gives (10). For the older functional this is Theorem 4 of Norm charges.

**The last statements.** The form $\langle B\Omega,A\Omega\rangle\mapsto\omega'(B^*A)$ is bounded, so
$\omega'(B^*A)=\langle B\Omega,TA\Omega\rangle$ with $0\le T\le c$. For $A,B,B'\in\mathcal P_{\rm loc}$ one has
$\langle B'\Omega,TAB\Omega\rangle=\omega'(B'^*AB)=\langle A^*B'\Omega,TB\Omega\rangle$. By Theorem 2 (c)
$T=\widehat f$, and
$\omega'(A)=\langle\Omega,\widehat fA\Omega\rangle=\int f\langle\Omega_\lambda,A_\lambda\Omega_\lambda\rangle d\mu$.

For the uniqueness let $\mathcal Z'$ be the diagonal algebra of the other decomposition. It commutes with the closures
of the fields. So $\mathcal Z'\subset\mathcal Z$ by Theorem 2 (c). Hence $\mathcal Z'$ commutes with $H$, and the
fields in the parts are defined for all $V$ and $h$ as above, from a countable dense set. Each $T\in\mathcal Z$
commutes with $\mathcal Z'$, since $\mathcal Z$ is abelian. So $T$ is decomposable, its parts commute with the fields,
and they are numbers. So $T\in\mathcal Z'$. $\square$

## 5. Proof of Theorem 4

(a) $\mathsf E\varphi_V(h)\mathsf E$ does not change if $h$ is translated, and it is continuous in $h$. So it is
$z_V\int h$. The bound is (1) with (5) of Operators, for one fixed $h$. By (6) of Operators and Theorem 1
$\mathsf E\varphi_{D(g)V}(h\circ g^{-1})\mathsf E=\mathsf E\varphi_V(h)\mathsf E$, and the integrals of $h$ and
$h\circ g^{-1}$ are equal. $D$ is completely reducible, as a representation that extends to the complexified group
$SL(2,\mathbb C)\times SL(2,\mathbb C)$. So the invariant linear map $V\mapsto z_V$ is zero on all parts that are not
scalars. By (8) of Operators and Theorem 1
$\mathsf E\varphi_{\mathsf Q_\alpha V}(h)\mathsf E=\mathsf E(Q_\alpha\varphi_V(h)\mp\varphi_V(h)Q_\alpha)\mathsf E=0$,
since $Q_\alpha\mathsf E=0$ and $\langle\psi',Q_\alpha\psi\rangle=\langle Q_\alpha^*\psi',\psi\rangle=0$ for
$\psi'\in\mathsf E\mathcal H$. The derivative $\partial_\nu V$ has the integral $\int\partial_\nu h=0$.

(b) For $z\in\mathcal M$ and points in $x_4>0$ let
$$
       S^z(x_1,\dots,x_n)=\big\langle z^*\Omega,[V_1(x_1)\cdots V_n(x_n)]\big\rangle
$$
with the vector of Operators, Lemma 2 (c). It is continuous for pairwise different points, invariant under
translations, and $S^1=S_{V_1\cdots V_n}$. For each word $F$
$$
     \langle z^*\Omega,[\mathsf q_\alpha F]\rangle=\langle z^*\Omega,Q_\alpha[F]\rangle=0,\qquad\langle z^*\Omega,[\bar{\mathsf q}_{\dot\alpha}F]\rangle=0                                             \tag{13}
$$
by Symmetry, Theorem 4 (a), and Theorem 1.

*Constancy.* Let the $V_i$ be chiral. By (5) of Symmetry
$$
    a\,t^\nu_{\alpha\dot\alpha}V_1e_\nu=-\mathsf Q_\alpha\bar{\mathsf Q}_{\dot\alpha}V_1-\bar{\mathsf Q}_{\dot\alpha}\mathsf Q_\alpha V_1=-\bar{\mathsf Q}_{\dot\alpha}(\mathsf Q_\alpha V_1) .
$$
Use (13) for $\bar{\mathsf q}_{\dot\alpha}$ and the word with the fields $\mathsf Q_\alpha V_1,V_2,\dots,V_n$. Only
the term in which $\bar{\mathsf Q}_{\dot\alpha}$ acts on the first field is left. So the distributional derivative of
$S^z$ in $x_1$ satisfies $\sum_\nu t^\nu_{\alpha\dot\alpha}\partial_\nu S^z=0$ for all $\alpha,\dot\alpha$. The four
matrices $t^\nu$ are linearly independent, so $\partial_\nu S^z=0$. The other points are treated in the same way,
after moving the field to the front. So $S^z$ is locally constant. The set of $n$ pairwise different points of the
half space $x_4>0$ in $\mathbb R^4$ is connected. So $S^z$ is constant.

*The value.* Let $\mathbf O_i=\mathbf O(V_i;f_i)$ be operators (1a) with $\int f_i=1$. They commute with $\widehat z$,
and $\mathsf E\mathbf O_i\mathsf E=z_{V_i}$, since $\mathsf E\varphi_V(g)\mathsf E=z_V\int g$ at a sharp time too. The
product $\mathbf O_1\cdots\mathbf O_n\Omega$ is the class of a word with separated supports, also if $\mathbf O_1$ is
translated by $\mathbf x$ in space. By constancy and Lemma 1
$$
   S^z=\big\langle z^*\Omega,\mathbf O_1\cdots\mathbf O_n\Omega\big\rangle=\big\langle\mathbf O_1^*z^*\Omega,e^{\mathrm i\mathbf x\cdot\mathbf P}\,\mathbf O_2\cdots\mathbf O_n\Omega\big\rangle
        \to\big\langle\mathbf O_1^*z^*\Omega,\mathsf E\,\mathbf O_2\cdots\mathbf O_n\Omega\big\rangle=\big\langle(zz_{V_1})^*\Omega,\mathbf O_2\cdots\mathbf O_n\Omega\big\rangle .
$$
By induction $S^z=\langle\Omega,zz_{V_1}\cdots z_{V_n}\Omega\rangle=\int z\prod_iz_{V_i}\,d\mu$. For $z=1$ this is the
first formula in (6). Since $S^z=\int z(\lambda)S^\lambda d\mu(\lambda)$ for all $z$ and for a countable dense set of
points, and $S^\lambda$ is continuous, it also gives the second one.

(c) *The symmetry.* On the $30$ fields of dimension $3$ and $\frac72$ of the older functional let
$\gamma V=\mathrm i^kV$, where the charge $k$ is the number of letters of chirality plus minus that of chirality
minus. The older functional is invariant under $\gamma$ by the exact lattice chirality, see §4 of Clustered sectors,
before Theorem 3. By (10) of Older fields the same holds for $\omega$ on the words of the fields $rV$, with
$\gamma rV=r\gamma V$. On $V_3$ and $V_{7/2}$ the map $r$ is invertible by Theorem 2 (c) there, so the $rV$ are all
$30$ fields. $\gamma$ is well defined, since $rV=0$ only for null fields, and $\gamma$ maps null fields of the older
functional to null fields.

The reflection changes the sign of the charge and is antilinear, so it commutes with $\gamma$. So
$\Gamma[F]=[\gamma F]$ preserves the scalar product of the words $F$ of these fields. They are total by Generation,
Theorem 2 (b). So $\Gamma$ is a unitary operator with $\Gamma\Omega=\Omega$. It commutes with the translations and
with $\mathsf E$, and $\Gamma\varphi_V(h)\Gamma^{-1}=\varphi_{\gamma V}(h)$ for the $30$ fields by (2) of Operators.
Hence $\Gamma\mathcal Z\Gamma^{-1}=\mathcal Z$, because by §3 $\mathcal Z$ is the commutant of these fields already.
The state $\widehat z\mapsto\langle\Omega,\widehat z\Omega\rangle=\int z\,d\mu$ is preserved. An automorphism of
$L^\infty$ of a standard probability space that preserves $\mu$ is given by an invertible map $\sigma$ of $\Lambda$,
up to null sets. $\varphi$ is a multiple of a bilinear with two letters of chirality plus, so
$\gamma\varphi=-\varphi$, and $z_\varphi\circ\sigma=\Gamma z_\varphi\Gamma^{-1}=z_{\gamma\varphi}=-z_\varphi$.

If $z_\varphi(\lambda)\ne z_\varphi(\lambda')$, the two sectors are not equivalent, because by (5) this number is the
limit of the field at infinity for all vectors of $\mathcal D_{\infty,\lambda}$. $\square$

For the other fields the rule $\Gamma\varphi_V(h)\Gamma^{-1}=\varphi_{\gamma V}(h)$ is not needed here. It is not
shown in the notes cited for all dimensions.

## 6. Proof of Theorem 5

**Free fields.** Fix $\bar w$ and the parity, and let $\mathcal V=\mathcal V_{\bar w}$. Let $\Phi(V;g)$ and
$\mathcal N^0$ be as in Short §2. If $\Phi(V;g)\Omega_0=0$ in the free theory for all $g$ with support in the open
half ball $\{|x|<1,x_4>0\}$, then $V\in\mathcal N^0$. Indeed the vector $\Phi(V;x)\Omega_0$ is analytic in $x_4>0$, so
$\Phi(V;h)\Omega_0=0$ for all functions $h$ at real time. For a local operator $A$ that is spacelike to the support of
$h$, $\Phi(V;h)A\Omega_0=\pm A\Phi(V;h)\Omega_0=0$. These vectors are dense, so $\Phi(V;h)=0$. $\mathcal V$ has finite
dimension, so there are finitely many $g_a$ such that the form
$$
       \Gamma(V,V')=\sum_a\big\langle\Phi(V;g_a)\Omega_0,\Phi(V';g_a)\Omega_0\big\rangle
$$
has the kernel $\mathcal N^0$.

**The form in a sector.** Let $I_q$ be as in Symmetry, Theorem 3, so that $O(I_qV;f)=O^{[q]}(E_qV;f)$, and let
$g_a^{(q)}$ be the profile $g_a$ at the scale $a_q$ with center on the plane $x_4=0$. For $V\in\mathcal V$ put
$X_{q,a}(V)=[\overline O(I_qV;g_a^{(q)})]$ and
$$
       G^q_\lambda(V,V')=\sum_a\big\langle X_{q,a}(V)_\lambda,X_{q,a}(V')_\lambda\big\rangle .
$$
The mean $\int G^q_\lambda d\mu=\sum_a\langle X_{q,a}(V),X_{q,a}(V')\rangle$ tends to $\Gamma(V,V')$ by Short, Theorem
1. The reflected fields are of the same kind by the proof of Theorem 5 there. The theorem is for the fields without
centering. By the same theorem for one field the numbers that are subtracted tend to zero.

*The variance.* $X_{q,a}(V)=\mathbf O\Omega$ and $X_{q,a}(V')=\mathbf O'\Omega$ with operators $\mathbf O,\mathbf O'$
of the kind (1a), which commute with $\mathcal Z$. For $z\in\mathcal M$ one has
$\int z(\lambda)\langle X_{q,a}(V)_\lambda,X_{q,a}(V')_\lambda\rangle d\mu=\langle\mathbf O\Omega,\widehat z\,\mathbf O'\Omega\rangle=\langle z^*\Omega,\mathbf O^*\mathbf O'\Omega\rangle$.
Hence, in $\mathsf E\mathcal H=L^2(\Lambda,\mu)$, the function
$\lambda\mapsto\langle X_{q,a}(V)_\lambda,X_{q,a}(V')_\lambda\rangle$ is $\mathsf EY_q$ with
$Y_q=\mathbf O^*\mathbf O'\Omega$. This is the class of a word of two fields, normalized at the level $q$. For each
$T\ge0$, by Short, Theorem 1, for four fields,
$$
  \int\big|\langle X_{q,a}(V)_\lambda,X_{q,a}(V')_\lambda\rangle\big|^2d\mu=\|\mathsf EY_q\|^2\le\|e^{-Ta_qH}Y_q\|^2\ \longrightarrow\ \|e^{-TH_0}Y\|^2\qquad(q\to\infty),                              \tag{14}
$$
where $Y$ is the vector of the same two free fields and $H_0$ the free Hamiltonian. For $T\to\infty$ the right side
tends to $|\langle\Omega_0,Y\rangle|^2=|\langle\Phi(V;g_a)\Omega_0,\Phi(V';g_a)\Omega_0\rangle|^2$. So the variance
tends to zero for $q\to\infty$. This is the argument of (12) in Clustered sectors. Along a subsequence
$G^q_\lambda\to\Gamma$ for almost every $\lambda$, for all entries in a basis of $\mathcal V$.

**Injectivity.** For such $\lambda$ and large $q$ in this subsequence the rank of $G^q_\lambda$ is at least that of
$\Gamma$. So its kernel has at most the dimension of $\mathcal N^0$. The kernel contains the space of all $V$ with
$\varphi_{I_qV,\lambda}=0$, since then $X_{q,a}(V)_\lambda=0$ by the last remark on sharp times in §4. This space
contains $I_q^{-1}\mathcal N$, and $\dim\mathcal N=\dim\mathcal N^0$ by Field equations, Theorem 1. So the three
spaces are equal, and $\varphi_{V,\lambda}=0$ only for $V\in\mathcal N$. There are countably many $\bar w$.

*The dimension.* Let $n$ vectors $\Phi(v_i;g_i)\Omega_0$ of one parity be linearly independent, with $g_i$ in the half
ball. The same argument shows that their images in $\mathcal H_\lambda$, normalized at the level $q$, have a Gram
matrix that tends to the free one along a subsequence, for almost every $\lambda$. So the dimension of this parity in
$\mathcal H_\lambda$ is at least $n$, for each $n$. $\square$

## 7. What this gives and what it does not

* **D12, representation.** Almost every sector is a representation of all local fields with
  $H_\lambda\ge|\mathbf P_\lambda|$ and a unique vacuum. It clusters by (5), and it is extremal: each part of its
  vacuum functional is a multiple of it. Several inequivalent sectors are allowed. One may take any $\lambda$ in a set
  of full measure. No rule singles out one of them.
* **D12, infrared conditions.** The functional has periodic links without a center twist and antiperiodic spin on all
  axes. The cutoff is removed first and then the period. It is not shown that a sector is a limit of boxes with some
  boundary condition. The charges $Q_{\alpha,\lambda}$ in a sector are the limits, on
  $\mathcal P_{{\rm loc},\lambda}\Omega_\lambda$, of $J_{4\alpha}(\eta_R\otimes\chi_R)$ for $R\to\infty$, with the
  smooth cutoff $\chi_R$ in space and the complex profile $\eta_R$ in time, as in (10) of Operators. By (5) all
  vectors of $\mathcal D_{\infty,\lambda}$, and so $e^{-\varepsilon H_\lambda}\psi$ for each
  $\psi\in\mathcal H_\lambda$, have the values of the vacuum $\lambda$ at infinity in each direction. A state with two
  different values at infinity, as for a domain wall, is not among them. In this sense, and only in this sense, walls
  and strings to infinity are separated from the sector. No representation with a wall or a string is constructed.
* **D08, D09, F01, F05, F10.** The statements of Operators hold in almost every sector. The vacuum of the sector is in
  the domain of all charges and their adjoints and is annihilated by them.
* **Clustered sectors.** Theorems 1 and 2 there are the analogue for words in 30 fields of the older functional, with
  means in place of limits. They do not use $e=0$, they keep the chessboard bounds in the parts, and they characterize
  the extreme points. Here $e=0$ is used, all dimensions are covered, the limits are pointwise and the decomposition
  is unique. No relation between the two measures is shown. The last step of Theorem 4 (c) and the variance in §6 are
  taken from there.

Not shown: that there is more than one sector, or only one; that $z_\varphi\ne0$; a mass gap in a sector; and a rate
in (5). (6) for one sector is the known argument for chiral fields. It is applied here to the interacting functional,
and only for separated points. No statement on contact terms or on products at one point is made. $e=0$ is known for
almost every coupling in an interval and the sequences of Symmetry, Proposition 1.

A chiral field is defined by $\bar{\mathsf Q}_{\dot\alpha}V=0$ in $\mathcal Q_{\bar w}$. Derivatives of chiral fields
are chiral, and by (5) of Symmetry so are all $\bar{\mathsf Q}_{\dot1}\bar{\mathsf Q}_{\dot2}V$. Their values are zero
by Theorem 4 (a). So by (6) their correlations with chiral fields vanish at different points. $\varphi$ is the only
chiral field identified here whose value may be different from zero.

## 8. Finite check

  python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_schedule_sectors_dec26.py

[The checker](check_overlap_schedule_sectors_dec26.py) makes $2954$ comparisons, most of them in exact numbers. It
tests

* (14) and the limit $T\to\infty$ in models with one, two and three sectors: the mean, the second moment and the norm;
* (9) with $\mathsf EAB\mathsf E=\mathsf EA\mathsf EB\mathsf E$ for operators at two of three sites, which do not
  preserve the sectors. For two operators at one site it fails. The means over boxes are not tested;
* in finite direct sums of matrix algebras that the commutant has the dimension of the number of sectors. There (2)
  and (10) hold by construction;
* that a full turn is $(-1)^{2j_1+2j_2}$ on the spins $j_1,j_2\le2$, and that a boost with an imaginary parameter
  turns the point of a one-particle vector;
* that the boxes of §3 are spacelike to a ball, the bound of the mean of $U(x)$, and the submersion in Lemma 1, with
  the case $E=0$ as a control;
* that the four matrices $t^\nu$ are linearly independent on each chirality;
* the step on ranks in §6 with a planted null space, and that it fails far from the limit.

It tests no estimate of the packets. (6), the decomposition of the operators and the uniqueness are not tested.

## 9. Review

Two separate agents of the same model family as the author read the note against the cited files. They share blind
spots with the author. One read §§1–3, the other §§4–8 and the checker. They found no false theorem. They found the
following points, which are repaired.

* A remark in §2 said that locality is not used in Theorem 1. This was false. The Euclidean form of locality is used,
  and the reader gave a covariant field without locality for which the statement fails.
* The uniqueness of the decomposition was claimed without a proof.
* The rule for the charge in Theorem 4 (c) was cited for all dimensions from a note that does not contain it. Now it
  is used only for the $30$ lowest fields, and §3 shows that they have the same commutant.
* The proof of (10) of Operators in a sector did not name what formula (4) of Norm charges needs.
* The operators at a sharp time were used in the sectors and not decomposed.
* §7 said too much on gate D12, on walls and strings and on Clustered sectors, and it said wrongly that $\varphi$ is
  the only known chiral field.
* Several groups of the checker could not fail. They are replaced.

Both read the repairs and accepted them. Their last remarks, on definitions, citations, the invariance of the sectors
under $\mathrm{Spin}(4)$ and one test, are included and were not read again.

This supports no grade. A reading by another model family is asked for, above all of §§2, 3 and 6.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.


## 10. Cross-family technical clarification

The sharp-time argument in §4 is written with bounded heat-sandwiched evaluations in response to the independent OpenAI Dot cross-family review of original exact head 67ab511194b654e904d6d8e589b3b896b73b4ec3 and proof blob 2a8a108443dec55c90e6285dc9c47cd85b20bb88, review 6517559276. The author-updated source 473efe919b185465bf6bc6bfd687c0249c1870ca (proof bdf416612d40bd39dcd2bb925d8165c91a3dc0ee) already pins the author's independently accepted repair of Operators, so that pin is retained exactly. All original scientific claims are unchanged. The original Claude authorship, claims and assumptions are retained. No score is proposed by this clarification.
