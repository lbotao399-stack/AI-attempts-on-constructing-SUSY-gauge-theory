# Thermal comparison of the true Hessian and the pair covariances

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17 and B08.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [response (1)–(2)](overlap_neutral_decay_response_dec24.md)
and [axial (1)–(3)](overlap_neutral_decay_axial_dec24.md)
through **0650d31d8d1d38a3e4bb9c0fd8d9321e9cc2ceea**.
Keep [target (1)–(3)](overlap_neutral_decay_target_dec24.md).
The free evaluation uses the same $N,b,m$ and spin seam
as the actual integral. Write $\mathrm f$ for this evaluation,
and keep the original real unit sphere norm on link axes.

## 1. Reading the rows

Anchor the frame at a specified external cell $x$. At each
other cell use a shortest coarse path in increasing axis
order from $x$, with a consistent choice at ties. Rotate
all the color slots in one cell together. As in
[first flat §§1–2](overlap_hard_correlations_flat_dec24.md)
these rotations are applied **after** differentiation,
with the rotated link axes at the starting cells.
The ordered paths and hard logarithms satisfy
$$
  \|1-C(Y,\mu)\|_p+\|X_e\|_p
     \le C_p(1+d_b(x,Y))^2\delta,\qquad \delta=\beta^{-\kappa/2},
                                                                    \tag{1}
$$
for hard links at $Y$. Each hard logarithm and coarse
chord has this estimate without the distance factor by
[freeze (1)](overlap_neutral_decay_freeze_dec24.md), where
for the chord we mean a coarse **face** before the frame
change. In the ball $d_b(x,Y)<N/(12b)$ an ordered loop
reading a coarse link uses at most $C(1+d_b(x,Y))^2$
coarse faces by interchanging steps and cancelling.
Outside, the displayed right side exceeds a constant
for large $\beta$. The hard logarithm has only been
conjugated. The frames are measurable in the prescribed
coarse links.

In this row frame, for a coarse direction $u$ based at $x$,
$$
 \boxed{\displaystyle
 \sum_{v\ \mathrm{coarse\ directions}}e^{c d_b(u,v)/b^8}
 \|-\beta^{-1}\partial_u\partial_v\log\mathcal Z
                              -(P_{\rm f})_{uv}\|_{17/16}
                 \le C b^{106}\beta^{-\kappa/4}.}                  \tag{2}
$$
Here $P_{\rm f}$ is the minimization in response §1 at
identity. For $P_C-P_{\rm f}$ use the factorization there.
In absolute row sums $J_C^*$ costs $C b^2$, $J_C,B_C,B_C^*$
cost $C$, and the hard inverse costs $C b^{44}$ with a
fixed exponential at scale $b^8$ by [trees (1)](overlap_neutral_decay_trees_dec24.md).
Indeed each face has at most four sides, each fine edge
touches six faces, and the coarse curl has $b^2$ transverse
copies. For the difference of inverses use the two
inverses around $K^0_{\rm f}-K^0$. This middle factor
has bounded row sum and bounded propagation. In each
difference of local factors use (1) at its location.
That location is joined to $x$ by the row multiplication.
Absorb its polynomial weight in a fraction of the
exponential along this path at cost $C b^{16}$.
These estimates hold termwise in the sum over paths
of matrix entries, using the deterministic exponential
majorants behind trees (1). Thus the row difference costs
at most $C_p b^{2+88+16}\delta$. Apply response (1)
for the remaining error, allowing bounded rotations
of its three coordinate components. This gives (2).

## 2. Two retained entries

Let $A=s_b(C')^{-1} B$ and use the corresponding $A_s$
of axial §3, at any $0\le m\le1$. For two individual
entries $F,G$ of $A$, allowing conjugation, write
$F_{\rm f},G_{\rm f}$ for their identity-link readings
with derivatives evaluated at identity. Use $x$ among
the four ends and $D_*$ for their diameter. For every
fixed finite $p\ge1$,
$$
 \boxed{\displaystyle
 \|\beta\operatorname{Cov}_c(F,G)
  -(\partial_i F_{\rm f})(K^0_{\rm f})_{\rm inv}^{ij}
                              (\partial_j G_{\rm f})\|_p
           \le C_p b^{112}\beta^{-\kappa/4}e^{-c_pD_*/b^8}.}        \tag{3}
$$
Use the individual term in response (2) at $(r,k)=(2,0)$.
Its error uses $b^{66}$. For a hard derivative of an
entry the deterministic bound of [jets (1)](overlap_neutral_decay_jets_dec24.md)
is $C b^2$ times a fixed exponential in the diameter
of its ends and mark. In its difference from the free
evaluation insert one changed stencil or one comparison
projection between the actual and flat resolvents,
also allowing the change of the marked stencil. Conditional
Jensen and (1) bound this difference in $L^p$ by
$$
     C_p b^3\delta
       \sum_{z\ \mathrm{cells}}
       (1+d_b(x,z))^2 e^{-c_p\operatorname{diam}(T\cup\{z\})},
$$
where $T$ consists of its ends and mark. The extra
inverse costs $Cb$ and a projected cell has exponentially
small probability by jets §1. For the changed stencil
at $z$ the hard factors have the needed bound **also
for their maximum in that cell** by the unmarked
condition and freeze (1). The change of a hard derivative
of $\exp X$ has the same bound. The contour argument
works across different gauge components.

Now telescope the two end factors and the hard inverse
between them as in §1. Use a fixed-rate sum at one end
with its $b^4$ hard coordinate count, then the inverse
row sums and the supremum at the other end. The largest
width cost is from the inverse change,
$b^{2+2+4+88+16}=b^{112}$. The changes at an end
use at most $b^{3+2+4+44+16}$. In either case the
sum of all factor diameters covers $D_*$ and the
distance to the changed cell. Reserve a fraction
of the weight for each. This proves (3). Its right
side tends to zero even summed over one other free cell.

No uniform statement on a prescribed atypical coarse
array was used. In (2) the frame changes with the
chosen row. In particular (2) alone does not compare
the entire random spectrum with the free one.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
