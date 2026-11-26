# Representative gauge Wick contractions in the bb endpoint sum

The [bare one-loop inventory](one_loop_inventory.md) is unchanged.
In the formulas below all gauge Taylor tensors are derivatives, not
polynomial coefficients; a cubic contributes 1/3!, and a quadratic
contributes 1/2!. The gauge covariance is color diagonal and symmetric
under exchange of the full gauge labels. Fermion contraction and
spin factors are kept in the original endpoint order.

## Gauge cubic

Strip epsilon_abc from both the two-gauge, one-gluino endpoint E1
and the gauge cubic S1g. In the gauge cubic, the stripped geometry
tensor is alternating because the full third derivative is symmetric
in combined geometry-color slots. No self-pair at the cubic survives
the color trace. For the fully crossed diagram use one representative
in which the two E1 gauge legs and the one spectator gauge leg attach
to the cubic in that order. Its color pairing is epsilon_abc times
epsilon_abc after the E1 gluino is contracted to the spectator;
it sums to 6. Each of the five other pairings equals it after relabeling
the complete cubic slots; color and geometry signs compensate.
Including the minus sign from the action and the E1 factorial, the
factor on the representative stripped geometry sum is -3.
Use this for the assembled vertex, not a single unsymmetrized path term.

## Cubic endpoint times the free spectator

Let I,J,K be full non-color gauge labels and R the gluino label. Use the
fully differentiated E2 tensor H_abc;d(I,J,K;R). The three invariants
are delta_ab delta_cd, delta_ac delta_bd, and delta_ad delta_bc.
They span because 3 tensor 3 decomposes into 1, 3 and 5 without
multiplicities. Their coefficients u,v,w are read out at color
assignments 112;2, 121;2 and 211;2. Contract I,J internally and K to
the free spectator. Tracing the internally paired color and the
spectator color gives 9u+3v+3w, with no spin sum implied. All three
Wick placements are equal by joint slot symmetry, so one representative
with this color trace has multiplier 3/3!=1/2.

There is a further reduction after contracting or summing I,J.
Joint gauge-slot exchange gives w(I,J,K;R)=v(J,I,K;R), and the
covariance is symmetric. Therefore only the 112;2 and 121;2
evaluations are necessary: use (9u+6v)/2 under the full symmetric
internal contraction. For a single ordered integrand before summation,
use all three coefficients unless the internal pair is symmetrized.
For a translational momentum implementation this permits using the
same loop domain and mapping (ell,mu,nu) to (-ell,nu,mu); it requires
the zero-mode rule to respect that involution.

These reductions do not supply an evaluated Wilson momentum sum.
The exact replay below uses zero-based geometry modes and a dense
symmetric geometry covariance to test the relabeling. S denotes the
already contracted spectator factor in the endpoint test. The outputs
5214 and 4752 are fixture values before factorials and the action sign.

```js
const D=[0,1,2], S=[1,-2,3], G=[[2,1,0],[1,3,1],[0,1,4]];
const eq=(a,b)=>+(a===b), eps=(a,b,c)=>(b-a)*(c-a)*(c-b)/2;
const u=(i,j,k)=>1+(i+j)**2+2*k;
const E=(a,b,c,h,i,j,k)=>eq(a,b)*eq(c,h)*u(i,j,k)
  +eq(a,c)*eq(b,h)*u(i,k,j)+eq(a,h)*eq(b,c)*u(j,k,i);
const P=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const check=(x,y)=>{if(x!==y)throw Error(x+" != "+y)};
let reduced=0, two=0;
for(const i of D)for(const j of D)for(const k of D){
 const a=E(0,0,1,1,i,j,k),b=E(0,1,0,1,i,j,k),c=E(1,0,0,1,i,j,k);
 reduced+=(9*a+3*b+3*c)*G[i][j]*S[k];
 two+=(9*a+6*b)*G[i][j]*S[k];
}
check(two,reduced);
for(const t of D){
 let sum=0;
 for(const i of D)for(const j of D)for(const k of D)
 for(const a of D)for(const b of D)for(const c of D)for(const h of D){
   check(E(a,b,c,h,i,j,k),E(b,a,c,h,j,i,k));
   check(E(a,b,c,h,i,j,k),E(a,c,b,h,i,k,j));
   const I=[i,j,k], A=[a,b,c], [s,v]=D.filter(x=>x!==t);
   sum+=E(a,b,c,h,i,j,k)*eq(A[t],h)*eq(A[s],A[v])*S[I[t]]*G[I[s]][I[v]];
 }
 check(sum,reduced);check(sum,5214);
}
for(const p of P){
 let sum=0;
 for(const i of D)for(const j of D)for(const k of D)
 for(const l of D)for(const m of D)for(const n of D){
   const I=[i,j,k], J=[l,m,n];
   const v=(j-i)*(1+i+j)*eps(l,m,n)*S[k]*I.reduce((x,t,s)=>x*G[t][J[p[s]]],1);
   for(const a of D)for(const b of D)for(const c of D){
    const col=[a,b,c],cubic=[];
    p.forEach((t,s)=>cubic[t]=col[s]);
    sum+=v*eps(a,b,c)*eps(...cubic);
   }
 }
 check(sum,4752);
}

```
