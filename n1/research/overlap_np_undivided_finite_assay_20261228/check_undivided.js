// Exact rational reference checker: centered ordered words at arbitrary Pfaffian rank.
// This tests algebra, not the interacting selected gauge integral.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function q(a,b=1n){if(b===0n)throw Error("zero denominator");const g=gcd(a,b);return b<0n?[-a/g,-b/g]:[a/g,b/g]}
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],
 mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const sub=(a,b)=>add(a,neg(b)),zero=q(0n),one=q(1n);
const Q=x=>q(BigInt(x));const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const matrix=(n,m)=>Array.from({length:n},()=>Array(m).fill(zero));
function setsk(A,i,j,v){A[i][j]=v;A[j][i]=neg(v)}
// O(n^3) exact skew elimination; no inverse of original B, including singular B.
function pf(A){A=A.map(r=>r.slice());const n=A.length;if(n%2)throw Error("odd");let d=one;
 for(let k=0;k<n;k+=2){
  let j=k+1;while(j<n&&A[k][j][0]===0n)j++;if(j===n)return zero;
  if(j!==k+1){[A[j],A[k+1]]=[A[k+1],A[j]];for(const row of A)[row[j],row[k+1]]=[row[k+1],row[j]];d=neg(d)}
  const a=A[k][k+1];d=mul(d,a);
  for(let i=k+2;i<n;i++)for(let l=i+1;l<n;l++)setsk(A,i,l,sub(A[i][l],div(sub(mul(A[k][i],A[k+1][l]),mul(A[k][l],A[k+1][i])),a)));
 }return d;
}
function ctr(B,Ci,F){const n=B.length,m=F.length;const D=matrix(m,m);
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){
  let v=zero;for(let a=0;a<n;a++)for(let b=0;b<n;b++)v=add(v,mul(F[i][a],mul(Ci[a][b],F[j][b])));
  setsk(D,i,j,neg(v));
 }
 const M=matrix(n+m,n+m);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)setsk(M,i,j,B[i][j]);
 for(let i=0;i<n;i++)for(let j=0;j<m;j++)setsk(M,i,n+j,F[j][i]);
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)setsk(M,n+i,n+j,D[i][j]);
 return pf(M); // coefficient in left-source order; field order multiplies (-1)^(m(m-1)/2).
}
// Independent direct finite exterior expansion in eta-first, lambda-last order.
function direct(B,Ci,F){const n=B.length,m=F.length;let P=new Map([[0,one]]);
 function addterm(i,j,c){if(c[0]===0n)return;if(i>=j)throw Error("ordered indices");const b=(1<<i)|(1<<j),next=new Map(P);
  for(const [mask,v] of P){if(mask&b)continue;let parity=0;for(let t=0;t<m+n;t++)if((mask>>t)&1)parity^=((t>i?1:0)+(t>j?1:0))&1;
   const k=mask|b,w=mul(parity?neg(c):c,v);next.set(k,add(next.get(k)||zero,w));
  }P=next;
 }
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)addterm(m+i,m+j,B[i][j]);
 for(let i=0;i<m;i++)for(let j=0;j<n;j++)addterm(i,m+j,F[i][j]);
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){let z=zero;for(let a=0;a<n;a++)for(let b=0;b<n;b++)z=add(z,mul(F[i][a],mul(Ci[a][b],F[j][b])));addterm(i,j,neg(z));}
 return P.get((1<<(m+n))-1)||zero;
}
const n=4,Ci=matrix(n,n);setsk(Ci,0,1,Q(-1));setsk(Ci,2,3,Q(1));
const basis=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Q(i===j?1:0)));
const sumrow=(a,b)=>a.map((v,i)=>add(v,b[i]));
const allrow=[[],[basis[0],basis[1]],[basis[1],basis[0]],[basis[0],basis[0]],[sumrow(basis[0],basis[2]),sumrow(basis[1],basis[3])],basis,[basis[2],basis[0],basis[3],basis[1]],[basis[0],basis[1],basis[2],basis[2]]];
let count=0,singular=0,saturated=0,nonzero=0;
for(let code=0;code<3**6;code++){const B=matrix(n,n);let a=code;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){setsk(B,i,j,Q(a%3-1));a=Math.floor(a/3)}
 const p=pf(B),iszero=p[0]===0n;
 for(const F of allrow){const b=ctr(B,Ci,F),z=direct(B,Ci,F);if(!eq(b,z))throw Error("border/exterior mismatch at "+code);count++;if(iszero)singular++;if(iszero&&b[0]!==0n)saturated++;if(b[0]!==0n)nonzero++}
}
if(!saturated||!nonzero)throw Error("degenerate check");
console.log("exact bordered/exterior comparisons",count,"singular",singular,"nonzero saturated",saturated,"nonzero total",nonzero,"PASS");
