// Exact modular resolvent/rank replay; analytical coercivity/pressure are not sampled.
const p=1000003;
let k=0;const ok=x=>{if(!x)throw Error('exact check '+k);k++;};
const mo=x=>(x%p+p)%p;
function px(a,n){let o=1;for(;n;n=Math.floor(n/2),a=mo(a*a))if(n%2)o=mo(o*a);return o;}
const iv=a=>px(a,p-2);
const mat=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>mo(f(i,j))));
const eye=n=>mat(n,n,(i,j)=>+(i===j));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const prod=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((t,v,a)=>mo(t+v*B[a][j]),0));
const add=(A,B,q=1)=>mat(A.length,A[0].length,(i,j)=>A[i][j]+q*B[i][j]);
function elimin(x){const A=x.map(r=>r.slice());let k=0;for(let col=0;col<A[0].length&&k<A.length;col++){
 let i=k;while(i<A.length&&!A[i][col])i++;if(i===A.length)continue;
 [A[i],A[k]]=[A[k],A[i]];const z=iv(A[k][col]);A[k]=A[k].map(v=>mo(v*z));
 for(let j=0;j<A.length;j++)if(j!==k){const z=A[j][col];A[j]=A[j].map((v,i)=>mo(v-z*A[k][i]));}k++;}return [k,A];}
function inv(A){const n=A.length;const x=A.map((r,i)=>r.concat(eye(n)[i]));const [k,g]=elimin(x);if(g.slice(0,n).some((r,i)=>r[i]!==1)||k<n)return null;return g.map(r=>r.slice(n));}
let state=71;function rng(){state=(48271*state)%2147483647;return state%17-8;}
const n=12,m=3,Q=mat(m,n,(i,j)=>i===Math.floor(j/4)?iv(2):0),Qt=tr(Q),P=prod(Qt,Q);
const tau=iv(2), w=iv(2);
let fixtures=0;
for(let z=0;z<240;z++){
 const F=mat(n,n,()=>rng()),K=add(F,tr(F),-1),D=inv(add(eye(n),K));if(!D)continue;
 const M=add(D,P,tau),kBad=z%7,E=mat(n,n,(i,j)=>+(i===j&&((i+2*z)%n)<kBad)),Ms=add(M,E);
 const X=inv(M),Y=inv(Ms);if(!X||!Y)continue;
 const R=prod(Q,prod(add(X,Y,-1),Qt));
 const C=prod(Q,prod(prod(X,prod(E,Y)),Qt));
 for(let i=0;i<m;i++)for(let j=0;j<m;j++)ok(R[i][j]===C[i][j]);
 ok(elimin(R)[0]<=kBad);
 const trace=A=>A.reduce((s,r,i)=>mo(s+r[i]),0);
 ok(trace(prod(Qt,Q))===m);
 fixtures++;
}
ok(fixtures>200);
// alpha=1/100, gamma=1/16, denominator 400.
const a=4,g=25;
ok(g>a);ok(12*a+10*g<400);ok(12*a+6*g<400);
console.log(JSON.stringify({fixtures,exact_checks:k}));
