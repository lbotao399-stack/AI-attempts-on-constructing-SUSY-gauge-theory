// Positive coefficient replay for actual algebraic Majorana/chiral contact structure.
const z=n=>Array.from({length:n},()=>Array(n).fill(0n));
const n=8,C=z(n);
for(let i=0;i<n;i+=2){C[i][i+1]=1n;C[i+1][i]=-1n;}
const mv=(A,x)=>A.map(row=>row.reduce((s,v,i)=>s+v*x[i],0n));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,i)=>s+x*B[i][j],0n)));
function pf(A){if(!A.length)return 1n;let p=0n;for(let j=1;j<A.length;j++){const keep=A.map((_,i)=>i).filter(i=>i!==0&&i!==j);p+=A[0][j]*(j%2?1n:-1n)*pf(keep.map(i=>keep.map(k=>A[i][k])));}return p;}
const trans=A=>A[0].map((_,i)=>A.map(row=>row[i]));
let state=7331n;const r=()=>{state=state*48271n%2147483647n;return state%11n-5n;};
const k=5;let tests=0;
const ok=v=>{if(!v)throw Error("failed assertion "+tests);tests++;};
for(let run=0;run<180;run++){
 const M=z(n);for(let i=0;i<n;i+=2){const d=BigInt((run+i)%7);M[i][i]=d;M[i+1][i+1]=d;}
 for(let i=0;i<4;i+=2)for(let j=4;j<n;j+=2){const a=r(),b=r(),B=[[a,b],[b,-a]];for(let t=0;t<2;t++)for(let u=0;u<2;u++){M[i+t][j+u]=B[t][u];M[j+u][i+t]=-B[t][u];}}
 const L=[];for(let q=0;q<k;q++){const v=Array.from({length:n},(_,i)=>((i>>2)===((q+run)%2)?r():0n)),w=mv(C,v);
 L.push(v.map((a,i)=>v.map((b,j)=>a*b+w[i]*w[j])));}
 const value=t=>{const H=M.map(r=>r.slice());for(let j=0;j<k;j++)for(let a=0;a<n;a++)for(let b=0;b<n;b++)H[a][b]+=t[j]*L[j][a][b]; const G=mul(C,H),Gt=trans(G);for(let a=0;a<n;a++)for(let b=0;b<n;b++)ok(G[a][b]===-Gt[a][b]);return pf(G);};
 const values=Array.from({length:1<<k},(_,mask)=>value(Array.from({length:k},(_,j)=>BigInt((mask>>j)&1))));
 const c=values.slice();
 for(let j=0;j<k;j++)for(let mask=0;mask<(1<<k);mask++)if(mask&(1<<j))c[mask]-=c[mask^(1<<j)];
 for(const x of c)ok(x>=0n);
 const t=Array.from({length:k},()=>r()+5n);
 const p=c.reduce((v,a,mask)=>v+a*t.reduce((l,z,j)=>l*((mask&(1<<j))?z:1n),1n),0n);
 ok(value(t)===p);
}
console.log(tests+" exact integer assertions");
