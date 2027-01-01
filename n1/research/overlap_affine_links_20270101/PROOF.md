# Why the transverse loss is quadratic

Write $F$ for the fundamental matrix and $d(u,v)=\|F(u)-F(v)\|$. Multiplication by any link on either side preserves this distance. Set $L_t(A,B)=(1-t)A+tB$.

## Normalization

In dimension two, the adjugate is linear. The [real span](AffineLinks/Special.lean) of the fundamental matrices therefore satisfies $A^*=\operatorname{adj}A$. If $A^* A=r^2 I$ with $r>0$, the matrix $A/r$ is unitary with determinant one. To check the determinant, use $\operatorname{adj}(A/r)(A/r)=\det(A/r) I$ and take the first diagonal entry.

For $D=F(u)-F(v)$, [unitary reduction to the relative link](AffineLinks/Radial.lean) gives $D^*D=d(u,v)^2 I$. For $A=L_t(F(u),F(v))$ the Gram matrix is therefore

$$ A^*A=(1-t(1-t)d(u,v)^2)I. $$

Call the normalized link $P_t(u,v)$. On $d\le1$ and $0\le t\le1$ its [distance to the segment](AffineLinks/Cost.lean) is
$1-\sqrt{1-t(1-t)d^2}\le t(1-t)d^2$.
In particular the two endpoint errors are at most $t(d+d^2)$ and $(1-t)(d+d^2)$. At heights separated by a third, the segment displacement is $d/3$. The two normalization errors add at most $d^2/2$ by [step_cost](AffineLinks/Vertical.lean).

## Ordered products

For arbitrary two-by-two matrices, in the indicated order,

$$ L_t(A,B)L_t(C,D)-L_t(AC,BD)=-t(1-t)(A-B)(C-D). $$

Take endpoints in SU(2) with $\|A-B\|,\|C-D\|\le r\le1$. Replacing the first and second interpolants by normalized matrices changes their product by at most $r^2/2$ in total, since the interpolants have norm at most one. The displayed term costs at most $r^2/4$. Each [ordered product](AffineLinks/Path.lean) therefore costs at most $3r^2/4$ relative to the affine blend of its endpoint products. The difference of two such blends is at most $e$ if their endpoint differences have norm at most $e$. This gives $e+3r^2/2$ for the [square](AffineLinks/Transverse.lean).

An upper link is $u v w^{-1}$. In a product of two such links the shared factors cancel. Both paths have the same remaining endpoint transports, so the upper error equals the original error at the translated site. For the last third of a longitudinal face, multiplying on the right by $w$ compares the last interpolant times $w$ directly with $uv$. The [joint test](Audit.lean.in) checks this orientation.

Finally $r=b/96$ gives $r+r^2\le b/95$ and $3r^2/2\le b/4608$. The latter also bounds the longitudinal quadratic loss. All bounds include their stated endpoints.
