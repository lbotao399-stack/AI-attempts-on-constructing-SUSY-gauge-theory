# Fixed-transfer tests for the curvature–gluino channel

This gives free amputated output form factors on the existing thermal
box. It does not calculate the interacting curvature–gluino contact.

For the first derivative jet of [the continuum target](pure_n1_targets.md),
let lambda_i denote the physical projected gluino letter D_i c. Write

    J_T = T_ab eps^{ij} lambda_i^a lambda_j^b,
    X_T = T_ab eps^{ij} lambda_i^a d_mu lambda_j^b.

Here d_mu is the centered transported difference. Exchanging two odd
letters gives a minus sign, and exchanging their spin indices in
eps^{ij} gives another. Thus the placement with the derivative on
the left equals +X_T for symmetric T and -X_T for antisymmetric T.
The antisymmetric J_T is zero as a bare local product. In the
singlet case, the exact centered product rule gives

    (1/2) delta_mu J_delta
      = delta_ab eps^{ij} (A_mu lambda_i)^a (d_mu lambda_j)^b.

A_mu is the parallel-transported shift average. The output bilinear
is periodic on the thermal seam. Combine real-axis identities
linearly for a complex derivative. For the singlet keep the exact
divergence separate from X_delta at finite spacing.

At identity links, use two Grassmann sources eta and zeta with
distinct spin labels i=1 and j=2 and momenta p and q. Strip i/a and
the color entry T_ab; the coefficient of eta*zeta in X_delta is
sin(aq_mu)+sin(ap_mu), while X_f with T_ab=eps_{abK} has
sin(aq_mu)-sin(ap_mu). The exact singlet divergence column instead
has sin(a(p+q)_mu). The projected continuum coefficients are the
sum and difference of the two ordered coefficients, after stripping
each channel's distinct color factor; the two projections are
separate observables, not two terms in one color component.

## Thermal fixture

On 4^3 x 6 use a=1, choose mu=1, and always take
(p2,p3,p4)=(0,0,pi/2), (q2,q3,q4)=(0,pi/2,pi/6).
For the first two rows move only the direction-1 momentum assignment.
Choose equal external adjoint colors in the singlet and colors 1,2
in the adjoint. Close the latter against a separated transported
F_23^3 spectator. Its free direction-2 source at r=-p-q gives the
same +i clover form factor in all four rows, since r2=0 and r3=-pi/2;
r is periodic and has r4=-2pi/3. The free transporter is the identity.
This does not remove the spectator's Ward variation or its transport
vertices in the interacting test.

| (p1,q1) | Naive singlet | Adjoint | Exact singlet |
|:--|--:|--:|--:|
| (0,pi/2) | 1 | 1 | 1 |
| (pi/2,0) | 1 | -1 | 1 |
| (pi/2,-pi/2) | 0 | -2 | 0 |
| (pi/2,pi/2) | 2 | 0 | 0 |

The first two rows have the same total momentum and determinant -2
in the two columns. Take a difference, rather than an exchange
average, to retain the adjoint signal. The last row is a zone-edge
artifact test, not a continuum matching point. There is no free
Wilson–Majorana amputation obstruction at these external fermion
momenta: each temporal sine is nonzero, so the squared Wilson
denominator is positive. This is a check of the projected tree
polynomials, not a demonstration of the loop coefficient, restored
supercurrent normalization, or completeness of operator mixing.

Exact arithmetic replay (Node.js):

```js
// Use momentum units pi/6; sin values below are used only on spatial axes.
const L = [4,4,4,6];
const mod = (x,n) => ((x%n)+n)%n;
const sin = x => {
  if(x%3) throw Error("expected spatial pi/2 units");
  return [0,1,0,-1][mod(x/3,4)];
};
const eps = (a,b,c) => (b-a)*(c-a)*(c-b)/2;
const want = [[1,1,1],[1,-1,1],[0,-2,0],[2,0,0]];
const rows = [[0,3],[3,0],[3,-3],[3,3]].map(([p1,q1],j) => {
  const p=[p1,0,0,3], q=[q1,0,3,1], r=p.map((x,i)=>-x-q[i]);
  for(const k of [p,q]) if(k.some((x,i)=>mod(x*L[i],12)!==(i===3?6:0)))
    throw Error("bad fermion mode");
  if(r.some((x,i)=>mod(x*L[i],12)) || -sin(r[2])!==1)
    throw Error("bad clover source");
  // Ordered coefficients of eta*zeta: two odd-slot exchanges give
  // one Grassmann minus and one spin-epsilon minus.
  const pair = (a,b,T) => T(a,b)*sin(q1) + T(b,a)*sin(p1);
  const row = [pair(1,1,(a,b)=>Number(a===b)),
               pair(1,2,(a,b)=>eps(a,b,3)), sin(p1+q1)];
  if(row.some((x,i)=>x!==want[j][i])) throw Error("bad row");
  return row;
});
if(rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]!==-2)
  throw Error("rank lost");

```
