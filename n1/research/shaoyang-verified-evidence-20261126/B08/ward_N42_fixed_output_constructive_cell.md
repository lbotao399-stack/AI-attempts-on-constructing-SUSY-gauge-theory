# B08: a derivative-free fixed-output cell and a validated continuation gate

**Scope.** Fixed original $N=42$, $t=14$, full probe, one admitted same-regulator compact history. The Ward source bounds are from the [finite symbolic threshold](ward_N42_full_source_symbolic_threshold.md) and the [pinned outward full-probe control](ward_finite_tree_interval_N42.log). The necessary output face/jet data are not available. This is an explicit conditional construction, not a physical fixed-output certificate or a running trajectory.

## Which observable must be held fixed

The locally read, pinned [PR158 §4, 9e1e1902](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L318-L338) designates $B(\beta,m)=\beta_0(\beta,m)$: the exact real terminal **coupling coordinate of the complete blocking construction**, with terminal mass coordinate $\mu_0$ separate. The source explicitly does not assert the interacting supplier and §6 requires same-history transport and kernel normalizers. No more specific evaluated coefficient extractor, actual two-parameter history, output enclosure, or derivative data were found in the cloud-local [staged intake](ward_actual_input_request.json). In particular the following are **not** substitutes for $B$: $\beta=4/g^2$ at input, $\mu_0$, the current-defect insertion also named $B_0$ in the source, a vacuum free energy, and an unrelated pure-gauge coupling extraction. To promote the gate, pin the actual extractor and complete admissible history that the coordinate refers to; fixed-temperature identity alone is not output admissibility.

## Ward mass faces now available at fixed cutoff, conditionally on the staged source proof

Use normalized scaled responses $\widetilde c=N^4c/g^2$, $\widetilde \tau=N^5\tau/g^2$, $\widetilde s=N^5s/g^2$. Let
$$
 D_s=\widetilde c_1\widetilde \tau_2-\widetilde c_2\widetilde\tau_1,\quad
 H_s=\widetilde s_2\widetilde\tau_1-\widetilde s_1\widetilde\tau_2 .
$$
At each positive $g$ where the common denominator is positive, $H_s/D_s=N\mathfrak m$. A fixed-output Ward zero is exactly $H_s=0$ on $D_s\ne0$; no derivative or redefinition of the mass coordinate is involved.

The bound $\max_i|a_i|\le203$ and channel error $\epsilon=1/20$ give the absolute perturbation price
$$
 E=4(203)\epsilon+2\epsilon^2=\frac{8121}{200}=40.605
$$
for either determinant (four linear product terms and two quadratic terms). Since $D_s^*>7737$ on the full mass window, $H_s^*(-1/2592)<-417/10$, and $H_s^*(0)>917/10$, exact rational consequences over the **whole** bare strip $0<g\le g_0$ are
$$
 D_s>7696.395,\qquad
 H_s(\beta,-1/2592)<-1.095,\qquad
 H_s(\beta,0)>51.095 .
$$
The same staged proof gives $Z>0$. The faces concern the original full compact measure. Both may be transferred to an admitted blocked rectangle only after an exact same-source identity or an independent error allowance smaller than these strict margins. A value enclosure is not a $C^1$ estimate.

## Conditional existence without Ward slopes or output jets

Choose a closed rectangle $K=[\beta_L,\beta_R]\times[-1/2592,0]$, wholly contained in one admitted complete blocking history with $\beta_L\ge4/g_0^2$. Suppose its terminal $B$ is continuous and actual outward coupling-face intervals, over the **entire mass face**, satisfy
$$
 \sup_m B(\beta_L,m)<T_- \le T_+<\inf_m B(\beta_R,m).               \tag{1}
$$
Reverse orientations if the proven face signs are reversed. For each desired output $T\in[T_-,T_+]$, the map $f_T=(B-T,H_s)$ has opposing signs on the matching faces. Poincaré–Miranda gives at least one solution of both equations in the interior. One proof clips $z-\eta f_T(z)$ componentwise to $K$ and applies Brouwer: the strict face signs force every fixed point into the interior, where it solves $f_T=0$. Thus this existence claim does **not** need a unique fixed-bare Ward root, a global graph, derivatives of the signed measure, or knowledge of $\mu_0$. It certifies existence separately at each target, not a single continuous branch.

Given outward same-law enclosures, bisect both coordinates, retain every small box in which both $B-T$ and $H_s$ may vanish, and discard the rest. The union always covers at least one real root, by the four faces above. With interval extensions whose widths converge to zero with the box widths, any limit point of retained boxes is a simultaneous root; without such enclosure convergence the finite retained union is still a verified enclosure but not a uniqueness result. The two coupling face inequalities (1) on a real admitted rectangle are the smallest still missing data for existence.

## Optional validated graph continuation by one weighted interval-contraction test

For uniqueness and continuation in an interior box $K_1=z_c+[-r,r]$, with strictly positive coordinate radii, take a fixed invertible real preconditioner $Y$ (e.g. a rational approximation to the inverse center Jacobian). Work with the same map $f_{T_0}=(B-T_0,H_s)$ and rigorous outward cell bounds on its **full** Jacobian; suitable dimensionless coordinate rescalings may be fixed and recorded before computing $Y$. Let $a$ be a componentwise bound on $|Y f_{T_0}(z_c)|$ and $Q$ a nonnegative matrix of componentwise upper bounds on $|I-YJ_f(K_1)|$. If
$$
 a+|Y e_1| h+Qr<r\quad\hbox{componentwise},                       \tag{2}
$$
then for every $|T-T_0|\le h$ the map $z\mapsto z-Y f_T(z)$ maps $K_1$ strictly into itself. Its Lipschitz constant in the radius-weighted infinity norm is at most $q=\max_i(Qr)_i/r_i<1$. The fixed point is the unique simultaneous zero in $K_1$ and varies continuously and in fact Lipschitz in $T$, with constant $\||Y e_1|\|_r/(1-q)$. No assumption of contraction of the physical RG map is used. Uniqueness refers only to this local box; to join continuation boxes require a verified shared root enclosure for the overlapping target range, not merely overlapping geometric boxes. If $H_s$ is nonzero or $D_s,Z$ cease to be admitted in a candidate chart, it must not be patched into the continuation.

Inequality (2) consumes actual same-history point data and derivative enclosures for **both** $B$ and $H_s$. The fixed-$N$ threshold gives neither; the missing output face test is absent already before attempting this stronger step. In particular no formal evaluation of (2) on the leading Fourier law establishes interacting continuation. These conditions do not imply an all-depth chart or the output mass-to-zero trajectory required by the original project.

## Exact checks

The first part checks the genuine signed Ward margins, using only the outward finite-tree caps and the conditional source threshold. The second checks geometry of the interval test on a synthetic coupled map; it is not a gauge-law evaluation.

~~~python
from fractions import Fraction as F
e=F(1,20)
err=4*203*e+2*e*e
assert err==F(8121,200)
assert F(7737)-err==F(1539279,200)
assert -F(417,10)+err==-F(219,200)
assert F(917,10)-err==F(10219,200)
# Toy f=(x+y/4−T, y+x/8+xy/32), box x,y in [-1,1].
# Inverse center Jacobian in rational arithmetic.
Y=[[F(32,31),F(-8,31)],[F(-4,31),F(32,31)]]
# For all x,y in the box, only the lower Jacobian row varies:
# d_21=y/32 and d_22=x/32.
Qr=[2*abs(row[1])/32 for row in Y]
def check(h):
    return [u+abs(row[0])*h for u,row in zip(Qr,Y)]
assert check(F(1,2))==[F(33,62),F(4,31)]
assert max(check(F(1,2)))<1
assert check(F(1))[0]==F(65,62)>1
print("N42 mass faces/rank pass; synthetic coupled target radius 1/2 passes, radius 1 fails")
~~~
