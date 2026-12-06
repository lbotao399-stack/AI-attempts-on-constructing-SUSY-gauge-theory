let count=0,seed=70331n;const rnd=()=>((seed=48271n*seed%2147483647n)%13n)-6n;
const ok=(b)=>{if(!b)throw Error("exact check "+count);count++};
const add=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]);
const mul=(a,b)=>{let c=Array(6).fill(0n);for(let i=0;i<6;i++)for(let j=0;j<6;j++){let t=i%3+j%3,z=(i>=3)+(j>=3);if(t<3&&z<2)c[t+3*z]+=a[i]*b[j]}return c};
function pf(A){if(!A.length)return [1n,0n,0n,0n,0n,0n];let q=Array(6).fill(0n);for(let j=1;j<A.length;j++){let ids=A.map((_,i)=>i).filter(i=>i&&i!==j);q=add(q,mul(A[0][j],pf(ids.map(i=>ids.map(k=>A[i][k])))),j%2?1n:-1n)}return q}
const tr=A=>A.reduce((s,r,i)=>s+r[i],0n), mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,a,k)=>s+a*B[k][j],0n))), Q=(v,A,u)=>v.reduce((s,vi,i)=>s+vi*A[i].reduce((s,a,j)=>s+a*u[j],0n),0n);
function z(n){return Array.from({length:n},()=>Array(n).fill(0n))}
function skew(n){const A=z(n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){A[i][j]=rnd();A[j][i]=-A[i][j]}return A}
for(let n of [2,4,6,8])for(let k=0;k<96;k++){
 const A=z(n),G=z(n);for(let i=0;i<n;i+=2){const a=rnd()<0n?-1n:1n;A[i][i+1]=a;A[i+1][i]=-a;G[i][i+1]=-a;G[i+1][i]=a}
 const B=skew(n),C=skew(n),u=Array.from({length:n},rnd),v=Array.from({length:n},rnd);
 const p=pf(A.map((r,i)=>r.map((a,j)=>[a,B[i][j],C[i][j],u[i]*v[j]-v[i]*u[j],0n,0n])));
 const GB=mm(G,B),GC=mm(G,C),B2=mm(GB,GB),T=tr(GB),R=Q(v,G,u);
 ok(p[3]===p[0]*R);
 ok(2n*p[4]===p[0]*(-2n*Q(v,mm(GB,G),u)+T*R));
 ok(8n*p[5]===p[0]*(8n*(Q(v,mm(B2,G),u)-Q(v,mm(GC,G),u))-4n*T*Q(v,mm(GB,G),u)+(4n*tr(GC)-2n*tr(B2)+T*T)*R));
}
const pm=(a,b)=>{const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
for(let k=0;k<256;k++){
 const x=rnd(),r=rnd(),h=Array.from({length:4},rnd),d=Array.from({length:6},rnd),b=Array.from({length:5},rnd);b.push(-b.reduce((s,t)=>s+t,0n));
 const p=Array(7).fill(0n),m=p.slice(),o=p.slice();
 for(let i=0;i<6;i++)for(const [par,L] of [[1n,p],[-1n,m],[0n,o]]){const a=[x,par*r*b[i],-x*d[i]];let ap=[1n];for(let j=0;j<4;j++){for(let l=0;l<ap.length;l++)L[l]+=h[j]*ap[l];ap=pm(ap,a)}}
 ok(p.slice(0,3).every((v,i)=>v===m[i]));
 ok(p.slice(0,2).every((v,i)=>v+m[i]===2n*o[i]));
 ok(p[3]-m[3]===2n*b.reduce((v,bi,i)=>v+r*bi*(-x*d[i])*(2n*h[2]+6n*h[3]*x)+h[3]*(r*bi)**3n,0n));
}
console.log(count+" exact staple-center and Pf-source algebra checks passed");
